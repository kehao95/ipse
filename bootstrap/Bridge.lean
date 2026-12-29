import Ledger

/-! Open a finite slice of Lean obligations. The inputs to the native search
are opaque judgments and ordered applications. A returned term must also
reconstruct an expression accepted at the unmodified Lean declaration. -/
open Lean Meta Elab Tactic
namespace HorosBridge

private structure Edge extends Arc where
  term : MVarId
  holes : Array MVarId
  deriving Inhabited

private structure Graph where
  tasks : Array MVarId
  edges : Array Edge := #[]

private def intern (s : Graph) (g : MVarId) : MetaM (Graph × Nat) := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let ctx := (← getLCtx).getFVarIds
  if goal.hasMVar || !(← isProp goal) then throwError "not a ground proposition"
  for i in [:s.tasks.size] do
    let h := s.tasks[i]!
    if (← h.getDecl).lctx.getFVarIds == ctx && (← isDefEqGuarded goal (← h.getType)) then
      return (s, i)
  return ({s with tasks := s.tasks.push g}, s.tasks.size)

abbrev Move := MVarId → MetaM (List MVarId)

private def add (s : Graph) (i : Nat) (label : String) (move : Move) (via : Option Origin := none) : MetaM Graph := do
  let state ← saveState
  try
    let g := (← mkFreshExprSyntheticOpaqueMVar (← s.tasks[i]!.getType)).mvarId!
    let holes := (← move g).toArray
    let mut acc := s
    let mut deps := #[]
    for h in holes do
      -- Reject just this speculative move if it reopens the same
      -- telescope under extra locals. Otherwise fresh binder IDs can
      -- hide an infinite backward loop. No negation follows from pruning.
      if via.isSome then
        let child ← instantiateMVars (← h.getType)
        if (← whnf child).isForall then
          let now := (← h.getDecl).lctx.getFVarIds
          for prev in s.tasks do
            let old := (← prev.getDecl).lctx.getFVarIds
            if old.size < now.size && old.all now.contains &&
                (← instantiateMVars (← prev.getType)) == child then failure
      let (new, j) ← intern acc h
      acc := new
      deps := deps.push j
    return {acc with edges := s.edges.push ⟨⟨i, deps, label, via⟩, g, holes⟩}
  catch ex =>
    if let .internal .. := ex then throw ex
    state.restore
    return s

private def applications (s : Graph) (i : Nat) (label : String) (term : Expr) :
    MetaM Graph :=
  add s i label fun g => g.apply term {newGoals := .all, approx := false}

-- Instantiate the first explicit object of a rule. Leading implicit
-- parameters are still constrained by both this object and the goal.
private def specialize (f : Expr) (x : Expr) (g : MVarId) : MetaM (List MVarId) := do
  let mut t ← inferType f
  let mut fn := f
  while t.isForall && !t.binderInfo.isExplicit do
    let y ← mkFreshExprMVar t.bindingDomain!
    fn := mkApp fn y
    t := t.bindingBody!.instantiate1 y
  unless t.isForall do failure
  unless ← isDefEq t.bindingDomain! (← inferType x) do failure
  g.apply (mkApp fn x) {newGoals := .all, approx := false}

-- One use of a conditional existential. The two child obligations are the
-- premise at the selected object, and the continuation with the same witness.
private def obtainAt (f x : Expr) (g : MVarId) : MetaM (List MVarId) := do
  let t ← whnf (← inferType f)
  unless t.isForall do failure
  unless ← isDefEq t.bindingDomain! (← inferType x) do failure
  let t ← whnf (t.bindingBody!.instantiate1 x)
  unless t.isArrow do failure
  unless ← isProp t.bindingDomain! do failure
  let out ← whnf t.bindingBody!
  unless out.isAppOf ``Exists do failure
  let h ← mkFreshExprSyntheticOpaqueMVar t.bindingDomain!
  let (_,rest) ← g.note (← mkFreshUserName `result) (mkApp2 f x h) out
  let rest ← rest.clear f.fvarId!
  return [h.mvarId!,rest]

-- Use the last premise of a local conditional to infer its hidden objects.
-- The candidate still has to discharge that premise and the continuation.
private def projectAt (f h : Expr) (g : MVarId) : MetaM (List MVarId) := do
  let (xs, _, body) ← forallMetaTelescopeReducing (← inferType f)
  let some last := xs.back? | failure
  unless body.isAppOf ``And do failure
  let a ← inferType last
  unless ← isDefEq a (← inferType h) do failure
  let body ← instantiateMVars body
  let fn ← instantiateMVars (mkAppN f xs.pop)
  if body.hasMVar || fn.hasMVar then failure
  let premise ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars a)
  let (_,rest) ← g.note (← mkFreshUserName `projection) (mkApp fn premise) body
  return [premise.mvarId!, ← rest.clear f.fvarId!]

private def expand (s : Graph) (i : Nat) (lemmas : Array Name) (history : Array Lemma) : MetaM Graph :=
    s.tasks[i]!.withContext do
  let ctx ← getLCtx
  let target ← whnf (← instantiateMVars (← s.tasks[i]!.getType))
  let mut graph := s
  let mut data := #[]
  let mut hypotheses := #[]
  for l in ctx do
    if l.isImplementationDetail then continue
    let t ← instantiateMVars l.type
    if ← isProp t then
      if ← isDefEqGuarded t target then return ← applications graph i s!"local#{l.index}" l.toExpr
      hypotheses := hypotheses.push l.toExpr
    else if !t.isSort then data := data.push l.toExpr
  let raw ← instantiateMVars (← s.tasks[i]!.getType)
  for item in history do
    let head := item.ty.getForallBody.getAppFn.constName?
    if head.isNone || (head != raw.getAppFn.constName? && head != target.getAppFn.constName?) then
      continue
    let src := some item.origin
    let label := "reuse[" ++ item.origin.key ++ "]"
    graph ← add graph i label (resume item none) src
    for slot in ← anchors item do
      for h in hypotheses do
        let pos := (← h.fvarId!.getDecl).index
        graph ← add graph i s!"{label}#{slot}=local#{pos}" (resume item (some (slot,h))) src
  let mut choices := #[]
  for n in lemmas do
    if let .recInfo _ := (← getConstInfo n) then
      if i == 0 then
        for h in hypotheses do
          graph ← add graph i n.toString fun g => do
            return (← g.induction h.fvarId! n).toList.map (·.mvarId)
    else choices := choices.push n
  if target.isForall then
    return ← add graph i "intro" fun g => do return [(← g.intro1P).2]
  if let some (_,x,y) := target.eq? then
    if ← isDefEqGuarded x y then
      return ← add graph i "refl" fun g => do g.refl; return []
  for h in hypotheses do
    let t ← whnf (← inferType h)
    if let some (_,a,b) := t.eq? then
      if a.isFVar || b.isFVar then
        let next ← add graph i "substitute" fun g => do return [← subst g h.fvarId!]
        if next.edges.size > graph.edges.size then return next
    if t.isAppOf ``And || t.isAppOf ``Exists then
      let next ← add graph i "destruct" fun g => do
        return (← g.cases h.fvarId!).toList.map (·.mvarId)
      if next.edges.size > graph.edges.size then return next
  for h in hypotheses do
    let t ← whnf (← inferType h)
    graph ← applications graph i s!"local#{(← h.fvarId!.getDecl).index}" h
    if t.isForall then
      for hyp in hypotheses do
        graph ← add graph i "project" (projectAt h hyp)
        graph ← add graph i "instantiate" (specialize h hyp)
    if target.isAppOf ``Exists && t.isForall then
      for x in data do
        graph ← add graph i "obtain" (obtainAt h x)
    if let some (_,x,y) := t.eq? then
      for flip in [false,true] do
        if (if flip then x else y).isFVar then
          graph ← add graph i "transport" fun g => do
            let r ← g.rewrite (← g.getType) h flip
            return (← g.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds

  let rules := if target.isAppOf ``True then #[``True.intro]
    else if target.isAppOf ``And then #[``And.intro]
    else if target.isAppOf ``Iff then #[``Iff.intro]
    else if target.isAppOf ``Or then #[``Or.inl, ``Or.inr]
    else if target.isAppOf ``Eq then #[``Eq.refl, ``Eq.symm]
    else #[]
  for n in rules ++ choices do
    graph ← add graph i n.toString fun g => g.applyConst n {newGoals := .all, approx := false}
  for n in choices do
    for x in data ++ hypotheses do
      graph ← add graph i n.toString fun g => do specialize (← mkConstWithFreshMVarLevels n) x g

  if target.isAppOf ``Exists then
    for x in data do
      graph ← add graph i "witness" fun g => do
        let p := target.appArg!
        let a := target.appFn!.appArg!
        unless ← isDefEq a (← inferType x) do failure
        let hole ← mkFreshExprSyntheticOpaqueMVar (mkApp p x)
        g.assign (mkApp4 (mkConst ``Exists.intro target.getAppFn.constLevels!) a p x hole)
        return [hole.mvarId!]
  return graph

private def question (s : Graph) : String := Id.run do
  let mut text := "horos1 question\n"
  for i in [:s.tasks.size] do
    text := text ++ s!"symbol J{i} T\n"
  for i in [:s.edges.size] do
    let e := s.edges[i]!
    let ty := e.inputs.foldr (fun j t => s!"P @J{j} {t}") s!"@J{e.head}"
    text := text ++ s!"given R{i} {ty}\n"
  return text ++ "goal @J0\nend\n"

-- The independent verifier first checks the application tree against the
-- exported slice. Replay only admits listed moves, never arbitrary Lean text.
private partial def replay (s : Graph) (tokens : Array String) (p node depth : Nat) :
    MetaM (Expr × Nat) := do
  if depth > 256 then throwError "deep proof"
  let mut pos := p
  while tokens[pos]? == some "A" do pos := pos+1
  let some tag := tokens[pos]? | throwError "missing rule"
  let some idx := (tag.drop 2).toString.toNat? | throwError "expected a rule"
  let some e := s.edges[idx]? | throwError "unknown rule"
  unless tag == s!"@R{idx}" && pos - p == e.inputs.size && e.head == node do
    throwError "rule mismatch"
  pos := pos+1
  for (j,h) in e.inputs.zip e.holes do
    let (val,next) ← replay s tokens pos j (depth+1)
    if ← h.isAssigned then
      unless (← instantiateMVars (mkMVar h)) == val do
        throwError "inconsistent repeated subproof"
    else h.assign val
    pos := next
  let result ← instantiateMVars (mkMVar e.term)
  if result.hasMVar then throwError "unfilled obligation"
  return (result, pos)

private def env (s : String) : IO String := do
  let some path ← IO.getEnv s | throw <| IO.userError s!"missing {s}"
  return path

private def runTool (bin : String) (args : Array String) : IO Unit := do
  let r ← IO.Process.output {cmd := bin, args}
  unless r.exitCode == 0 do throw <| IO.userError s!"{bin} failed: {r.stderr} {r.stdout}"

private def solve (g : MVarId) (name : String) (lemmas : Array Name) : MetaM Unit := g.withContext do
  let root := (← env "HOROS_OUT") ++ "/" ++ name
  let bin ← env "HOROS_BIN"
  let replayOnly := (← IO.getEnv "HOROS_REPLAY") == some "1"
  -- The opaque Horn graph is not the original theorem. Bind every local
  -- (including unused premises) in order and also compare the final derivation.
  let locals := (← getLCtx).getFVarIds.map mkFVar
  let decl ← mkForallFVars locals (← instantiateMVars (← g.getType))
    (usedLetOnly := false) (generalizeNondepLet := false)
  let file := (← IO.getEnv "HOROS_NET").getD ""
  let policy := (← IO.getEnv "HOROS_POLICY").getD "all"
  if !file.isEmpty && (← System.FilePath.pathExists file) then
    runTool (bin ++ "/network") #[file]
  let history ← readHistory file name policy
  let mut nodes := #[]
  let mut slots : Std.HashMap FVarId Nat := {}
  let mut s : Graph := ⟨#[g], #[]⟩
  let mut i := 0
  let mut report := s!"{name} {reprStr decl}\n"
  while i < s.tasks.size do
    if s.tasks.size > 384 then
      unless replayOnly do IO.FS.writeFile (root ++ ".overflow") report
      throwError "Horos slice budget"
    let n := s.tasks[i]!
    let t ← ppGoal n
    report := report ++ s!"J{i} {t}\n"
    if !file.isEmpty then
      let bound ← n.withContext do
        mkForallFVars ((← getLCtx).getFVarIds.map mkFVar) (← instantiateMVars (← n.getType))
      -- Preserve shared locals across siblings. Identically printed
      -- declarations in different branches may denote different witnesses.
      let mut scope := #[]
      for l in (← n.getDecl).lctx do
        let id := slots.getD l.fvarId slots.size
        slots := slots.insert l.fvarId id
        scope := scope.push (toJson (l.index, id))
      let data := Portable.encode bound
      let _ ← IO.ofExcept (Portable.decode data)
      let node := Json.arr #[.str "lean4", data, .str t.pretty, .arr scope]
      nodes := nodes.push node.compress
    s ← expand s i lemmas history
    i := i+1
  for j in [:s.edges.size] do
    let e := s.edges[j]!
    if e.head == 0 && e.inputs.isEmpty then
      throwError "target already supplied as a fact"
    report := report ++ s!"R{j} {e.rule} {e.inputs} -> J{e.head}\n"
  let slice : Slice := {name, nodes, edges := s.edges.map (·.toArc)}
  let q := root ++ ".question"
  let p := root ++ ".proof"
  let b := root ++ ".bundle"
  let snapshot := (← IO.getEnv "HOROS_SNAPSHOT").getD ""
  let fromNet := replayOnly && !snapshot.isEmpty
  if replayOnly && !fromNet then
    unless (← IO.FS.readFile q) == question s && (← IO.FS.readFile (root ++ ".map")) == report do
      throwError "changed obligations"
  else
    IO.FS.writeFile q (question s)
    IO.FS.writeFile (root ++ ".map") report
    if fromNet then
      IO.FS.writeFile p (← slice.recover file snapshot)
    else
      let r ← IO.Process.output {cmd := bin ++ "/prove", args := #[q,p]}
      if r.exitCode != 0 then
        if r.exitCode == 2 then slice.record file
        throwError "Horos search failed: {r.stderr} {r.stdout}"
    runTool (bin ++ "/horos") #["check",q,p,"--save",b]
  runTool (bin ++ "/horos") #["replay",q,b]
  let head := "horos1 bundle" ++ ((question s).drop "horos1 question".length
    |>.dropEnd "end\n".length |>.toString)
  let bundle ← IO.FS.readFile b
  unless bundle.startsWith head do throwError "invalid bundle header"
  let tokens := ((bundle.drop head.length).toString.splitToList Char.isWhitespace).filter (· != "") |>.toArray
  unless tokens[0]? == some "term" do throwError "wrong proof"
  let (val,pos) ← replay s tokens 1 0 0
  unless tokens.extract pos tokens.size == #["end"] do throwError "trailing proof data"
  let proof ← mkLambdaFVars locals val (usedLetOnly := false) (generalizeNondepLet := false)
  let record := reprStr proof
  if replayOnly && !fromNet then
    unless (← IO.FS.readFile (root ++ ".term")) == record do throwError "changed elaborated proof"
  else
    IO.FS.writeFile (root ++ ".term") record
  if !file.isEmpty then
    let path := tokens.filterMap fun tag =>
      if tag.startsWith "@R" then (tag.drop 2).toString.toNat? else none
    let mut seen := #[]
    let mut interfaces : Array Expr := #[]
    let mut pubs := #[]
    let mut uses := #[]
    for idx in path do
      let e := s.edges[idx]!
      if let some via := e.via then uses := uses.push via.key
      if e.inputs.isEmpty || seen.contains idx then continue
      seen := seen.push idx
      -- Harvest proper compositions, not single rule instantiations.
      if e.head != 0 && !e.inputs.any (fun j =>
          path.any fun k => s.edges[k]!.head == j && !s.edges[k]!.inputs.isEmpty) then continue
      let sub ← instantiateMVars (mkMVar e.term)
      let (ty,f) ← extract s.tasks[e.head]! sub
      if e.head != 0 && (← isDefEqGuarded ty decl) then continue
      if interfaces.contains ty then continue
      interfaces := interfaces.push ty
      pubs := pubs.push (idx, ← publish ty f)
    let closed := {slice with tree := path, exports := pubs}
    closed.record file
    if fromNet then
      unless (← IO.FS.readFile snapshot).startsWith (← IO.FS.readFile file) do
        throwError "changed proof or exports"
    logInfo m!"network {name} offered={history.size} exported={pubs.size} used={uses}"
  g.assign val
  logInfo m!"horos {name} nodes={s.tasks.size} edges={s.edges.size} term_tokens={pos-1}"

elab "horos_prove" rules:(ident)* : tactic => do
  let some decl ← Term.getDeclName? | throwError "expected a named declaration"
  let lemmas ← rules.mapM fun r => resolveGlobalConstNoOverload r
  liftMetaTactic fun g => do
    solve g decl.toString lemmas
    return []

end HorosBridge
