import GenerateProof

/-! Open a finite slice of Lean obligations. The inputs to the native search
are opaque judgments and ordered applications. A returned term must also
reconstruct an expression accepted at the unmodified Lean declaration. -/
open Lean Meta Elab Tactic
namespace IpseBridge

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

private def matchHistory (graph : Graph) (i : Nat) (target : Expr)
    (history : Array Lemma) (hypotheses : Array Expr) (live := false) : MetaM Graph := do
  let mut graph := graph
  let raw ← instantiateMVars (← graph.tasks[i]!.getType)
  let grow ← Generation.enabled
  let mut projected := #[]
  let localPred := raw.getAppFn.isFVar && raw.getAppNumArgs > 0
  if grow && (localPred || raw.getAppFn.isConst) then
    for item in history do
      let tail := item.ty.getForallBody
      if !Generation.canProject item then continue
      if !localPred && !tail.getUsedConstants.contains raw.getAppFn.constName! then continue
      for part in ← Generation.projections item do
        projected := projected.push part
  for item in history ++ projected, k in [:history.size + projected.size] do
    let head := item.ty.getForallBody.getAppFn.constName?
    if head.isNone then
      if k < history.size || !localPred ||
          item.ty.getForallBody.getAppNumArgs != raw.getAppNumArgs then continue
    else if head != raw.getAppFn.constName? && head != target.getAppFn.constName? then
      continue
    if grow then
      if let some (t,_,_) := target.eq? then
        if let some (u,_,_) := item.ty.getForallBody.eq? then
          if let some a := t.getAppFn.constName? then
            if let some b := u.getAppFn.constName? then
              if a != b then continue
    let src := some item.origin
    let label := if live then s!"live[{item.origin.edge}]" else s!"reuse[{item.origin.key}]"
    graph ← add graph i label (resume item none) src
    for slot in ← anchors item do
      for h in hypotheses do
        let pos := (← h.fvarId!.getDecl).index
        graph ← add graph i s!"{label}#{slot}=local#{pos}" (resume item (some (slot,h))) src
  return graph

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
  graph ← matchHistory graph i target history hypotheses
  let grow ← Generation.enabled
  let mut choices := #[]
  let auto ← if grow && lemmas.isEmpty then Generation.rules (i == 0) target hypotheses else pure #[]
  for n in lemmas ++ auto do
    if let .recInfo _ := (← getConstInfo n) then
      if i == 0 then
        for h in hypotheses do
          graph ← add graph i n.toString fun g => do
            return (← g.induction h.fvarId! n).toList.map (·.mvarId)
    else choices := choices.push n
  if target.isForall then
    if grow && !graph.edges.any (fun e => e.head == i && e.rule.startsWith "induct[") then
      if let some f ← Generation.discover target hypotheses then
        let previous := graph.edges.size
        if f.members.size > 1 then
          graph ← add graph i "project-family" (Generation.request f)
        if f.members.size == 1 || previous < graph.edges.size then
          let j := if f.members.size == 1 then i else graph.edges.back!.inputs[0]!
          if !graph.edges.any (fun e => e.head == j && e.rule.startsWith "induct[") then
            graph ← add graph j s!"induct[{f.members.size}]" (Generation.induction f)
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
  let mut text := "ipse1 question\n"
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

-- Find finite trees in the currently generated graph. The first tree for
-- each task is enough to detect readiness. The native checker still verifies
-- the final selected tree against the full slice.
private def available (s : Graph) (known : Array (Option Nat) := #[]) :
    Array (Option Nat) := Id.run do
  let mut trees := known ++ Array.replicate (s.tasks.size - known.size) none
  let mut changed := true
  while changed do
    changed := false
    for e in s.edges, j in [:s.edges.size] do
      if trees[e.head]!.isSome || !e.inputs.all (fun i => trees[i]!.isSome) then continue
      trees := trees.set! e.head (some j)
      changed := true
  return trees

-- Store one rule per task during closure and unfold only the candidate
-- being published. A shared proof DAG may represent a much larger tree.
private partial def proofTokens (s : Graph) (trees : Array (Option Nat))
    (i : Nat) (tokens : Array String := #[]) : Option (Array String) := do
  if tokens.size >= 4096 then none else do
    let j ← trees[i]!
    let e := s.edges[j]!
    let tokens := (tokens ++ Array.replicate e.inputs.size "A").push s!"@R{j}"
    e.inputs.foldlM (fun acc child => proofTokens s trees child acc) tokens

private structure Live where
  bin : String
  db : String
  source : String
  trace : String
  polls : Nat

private def Live.read (live : Live) (after : Nat) : IO (Array (Nat × String × String)) := do
  let r ← IO.Process.output {
    cmd := live.bin, args := #["lean-read", live.db, toString after, live.source]}
  unless r.exitCode == 0 do throw <| IO.userError s!"lean-read failed: {r.stderr}"
  let mut rows := #[]
  let mut cursor := after
  for line in r.stdout.splitOn "\n" do
    if line.isEmpty then continue
    let [id, source, payload] := line.splitOn "\t"
      | throw <| IO.userError "invalid live Lean row"
    let some id := id.toNat? | throw <| IO.userError "invalid live Lean row id"
    unless id > cursor && source != live.source do
      throw <| IO.userError "invalid live Lean row order or source"
    rows := rows.push (id, source, payload)
    cursor := id
  return rows

private def Live.log (live : Live) (line : String) : IO Unit :=
  IO.FS.withFile live.trace .append fun out => out.putStrLn line

private def Live.write (live : Live) (command suffix : String) (data : Json) : IO Unit := do
  let input := live.trace ++ suffix
  IO.FS.writeFile input (data.compress ++ "\n")
  runTool live.bin #[command, live.db, live.source, input]

private def Live.load (live : Live) : IO (Option Json) := do
  let r ← IO.Process.output {cmd := live.bin, args := #["lean-load", live.db, live.source]}
  unless r.exitCode == 0 do throw <| IO.userError s!"lean-load failed: {r.stderr}"
  if r.stdout.isEmpty then return none
  return some (← IO.ofExcept (Json.parse r.stdout))

-- This is an environment-change check, in addition to the independent
-- kernel check. The row's direct declaration references must still have
-- the same types and bodies in the receiving environment.
private def fingerprints (refs : Array Name) : MetaM Json := do
  let mut result := #[]
  for n in refs do
    let info ← getConstInfo n
    let body := info.value? (allowOpaque := true)
    let reduction := match info with
      | .recInfo v => toJson (v.rules.map (fun r => r.rhs.hash.toNat))
      | .inductInfo v => toJson (v.ctors.map toString)
      | _ => Json.null
    result := result.push (Json.arr #[toJson n.toString, toJson info.type.hash.toNat,
      toJson (body.map (·.hash.toNat)), reduction])
  return .arr result

private def offerFingerprint (ty proof : Expr) : MetaM Json :=
  fingerprints ((ty.getUsedConstants ++ proof.getUsedConstants).foldl
    (fun refs n => if refs.contains n then refs else refs.push n) #[])

-- Check the portable declaration and its environment before attempting
-- to assign a receiving goal.
private def readOffer (id : Nat) (payload : String) : MetaM (Lemma × Nat) := do
  let json ← IO.ofExcept (Json.parse payload)
  let .arr #[.str "lean4", sig, body, _, dependencies, .arr #[producerGoal, .arr tree]] := json
    | throwError "invalid live Lean offer"
  let ty ← IO.ofExcept (Portable.decode sig)
  let f ← IO.ofExcept (Portable.decode body)
  Portable.certify ty f
  unless (← offerFingerprint ty f) == dependencies do
    throwError "changed live Lean declarations"
  let goal ← IO.ofExcept producerGoal.getNat?
  unless goal != 0 && !tree.isEmpty do throwError "invalid live Lean proof origin"
  return (⟨⟨0, id⟩, ty, f⟩, goal)

private def render (s : Graph) (decl : Expr) (name : String) : MetaM String := do
  let mut report := s!"{name} {reprStr decl}\n"
  for n in s.tasks, i in [:s.tasks.size] do
    report := report ++ s!"J{i} {← ppGoal n}\n"
  for e in s.edges, i in [:s.edges.size] do
    report := report ++ s!"R{i} {e.rule} {e.inputs} -> J{e.head}\n"
  return report

private def tryPublish (live : Live) (s : Graph) (decl : Expr) (trees : Array (Option Nat))
    (published : Array Nat) : MetaM (Option Nat) := do
  for i in [1:s.tasks.size] do
    if published.contains i then continue
    -- Harvest proper compositions. Each rule and every child in this tree
    -- arose from expanding this still-running proof search.
    let some tokens := proofTokens s trees i | continue
    let branches := tokens.filter fun tag =>
      if let some j := (tag.drop 2).toString.toNat? then !s.edges[j]!.inputs.isEmpty
      else false
    if branches.size < 2 && !(trees[i]!.any fun j => s.edges[j]!.rule.startsWith "induct[") then continue
    let st ← saveState
    let candidate ← try
      let (sub, pos) ← replay s tokens 0 i 0
      unless pos == tokens.size do failure
      let (ty, f) ← extract s.tasks[i]! sub
      if ← isDefEqGuarded ty decl then failure
      let .arr #[tag, sig, body, description] ← publish ty f | failure
      let data := Json.arr #[tag, sig, body, description, ← offerFingerprint ty f,
        .arr #[toJson i, toJson tokens]]
      -- Check the actual bytes offered across the process boundary as well.
      let _ ← readOffer 0 data.compress
      pure (some data)
    catch ex =>
      if let .internal .. := ex then throw ex
      pure none
    st.restore
    let some data := candidate | continue
    live.write "lean-put" ".payload" data
    live.log s!"published J{i} {String.intercalate " " tokens.toList}; root open"
    return some i
  return none

private def matchOffer (s : Graph) (i : Nat) (item : Lemma) : MetaM Graph :=
    s.tasks[i]!.withContext do
  let target ← whnf (← instantiateMVars (← s.tasks[i]!.getType))
  let mut hypotheses := #[]
  for l in ← getLCtx do
    if !l.isImplementationDetail && (← isProp (← instantiateMVars l.type)) then
      hypotheses := hypotheses.push l.toExpr
  matchHistory s i target #[item] hypotheses true

private def expandAll (s : Graph) (lemmas : Array Name) : MetaM Graph := do
  let mut s := s
  let mut i := 0
  while i < s.tasks.size do
    if s.tasks.size > 384 then throwError "Ipse slice budget"
    s ← expand s i lemmas #[]
    i := i + 1
  return s

private structure Receiver where
  graph : Graph
  known : Array (Option Nat)
  cursor : Nat := 0
  digest : UInt64 := 0
  history : Array (String × Lemma × Nat) := #[]

private def Receiver.accept (state : Receiver) (live : Live) (lemmas : Array Name)
    (row : Nat × String × String) : MetaM Receiver := do
  let (id, source, payload) := row
  let mut state := {state with cursor := id, digest := mixHash state.digest (hash row)}
  let (item, goal) ← try
    readOffer id payload
  catch ex =>
    if let .internal .. := ex then throw ex
    let reason := (← ex.toMessageData.toString).replace "\n" " "
    live.log s!"rejected {id} {source} {reason}"
    return {state with digest := mixHash state.digest (hash reason)}
  let mut s := state.graph
  state := {state with
    history := state.history.push (source, item, goal)
    digest := mixHash state.digest 1}
  let tasks := s.tasks.size
  let edges := s.edges.size
  -- Visit existing waits and new needs from this offer. Keep the
  -- existing local edges and all previously certified offers.
  let mut i := 0
  while i < s.tasks.size do
    if s.tasks.size > 384 then throwError "Ipse slice budget"
    if i < tasks then
      s ← matchOffer s i item
    else
      for (_, rule, _) in state.history do
        s ← matchOffer s i rule
      s ← expand s i lemmas #[]
    i := i + 1
  for e in s.edges.extract edges s.edges.size, j in [edges:s.edges.size] do
    if let some via := e.via then
      let some (supplier, _, goal) := state.history.find? (fun (_, rule, _) => rule.origin == via)
        | throwError "missing live source"
      live.log s!"matched {via.edge} {supplier} R{j} J{e.head} {e.inputs} from J{goal}"
  if s.edges.size == edges then live.log s!"unmatched {id} {source}"
  return {state with graph := s, known := available s state.known}

private def liveConfig (decl : Expr) (lemmas : Array Name) : MetaM Json := do
  let base := #[Portable.encode decl, toJson (lemmas.map toString),
    ← fingerprints (lemmas ++ decl.getUsedConstants)]
  return .arr (if ← Generation.enabled then base.push (.str "generation1") else base)

private def saveReceiver (state : Receiver) (live : Live) (config : Json) (initial : String)
    (decl : Expr) : MetaM Unit := do
  let report ← render state.graph decl live.source
  live.write "lean-save" ".checkpoint" (.arr #[.str "consumer1", config, .str initial,
    toJson state.cursor, toJson state.digest.toNat, .str report])

private def restoreReceiver (state : Receiver) (live : Live) (config : Json) (initial : String)
    (decl : Expr) (lemmas : Array Name) : MetaM Receiver := do
  let some data ← live.load | throwError "missing live Lean consumer checkpoint"
  let .arr #[.str "consumer1", prevConfig, .str prevInitial, cursor, digest, .str report] := data
    | throwError "invalid live Lean consumer checkpoint"
  unless config == prevConfig && initial == prevInitial do
    throwError "changed live Lean consumer environment or initial waits"
  let cursor ← IO.ofExcept cursor.getNat?
  let digest ← IO.ofExcept digest.getNat?
  let mut state := state
  if cursor != 0 then
    for row in ← live.read 0 do
      if row.1 > cursor then break
      if state.known[0]!.isSome then throwError "changed live Lean consumer checkpoint prefix"
      state ← state.accept live lemmas row
  unless state.cursor == cursor && state.digest.toNat == digest &&
      (← render state.graph decl live.source) == report do
    throwError "changed live Lean consumer checkpoint prefix"
  live.log s!"resumed cursor={state.cursor} nodes={state.graph.tasks.size}"
  return state

private def receive (live : Live) (state : Receiver) (lemmas : Array Name)
    (decl : Expr) (initial : String) (replayOnly : Bool) : MetaM Receiver := do
  let config ← liveConfig decl lemmas
  let mut state := state
  if !replayOnly then
    if (← IO.getEnv "IPSE_LIVE_RESUME") == some "1" then
      state ← restoreReceiver state live config initial decl lemmas
    else
      saveReceiver state live config initial decl
  if state.known[0]!.isSome then return state
  let limit := ((← IO.getEnv "IPSE_LIVE_ROWS").getD "384").toNat?.getD 0
  let mut rows := 0
  for _ in [:live.polls] do
    for row in ← live.read state.cursor do
      if rows >= limit then return state
      state ← state.accept live lemmas row
      rows := rows + 1
      if !replayOnly then saveReceiver state live config initial decl
      if state.known[0]!.isSome then return state
    IO.sleep 50
  return state

private def saveProducer (live : Live) (steps : Nat) (config : Json)
    (published : Array Nat) (pending : List Nat) (report : String) : IO Unit :=
  live.write "lean-save" ".checkpoint" (.arr #[
    .str "producer2", toJson steps, config, toJson published, toJson pending, .str report])

-- Deterministically rebuild the process-local goals at resume, validating
-- the recorded rule inputs and pending agenda before continuing expansion.
private def advance (s : Graph) (i : Nat) (pending : List Nat) (lemmas : Array Name) :
    MetaM (Graph × List Nat) := do
  if s.tasks.size > 384 then throwError "Ipse slice budget"
  let next ← expand s i lemmas #[]
  return (next, List.range' s.tasks.size (next.tasks.size - s.tasks.size) ++ pending)

private def producer (live : Live) (mode : String) (g : MVarId) (decl : Expr)
    (lemmas : Array Name) (root : String) : MetaM (Graph × Array (Option Nat)) := do
  let mut s : Graph := ⟨#[g], #[]⟩
  let mut steps := 0
  let mut pending := [0]
  let mut published : Array Nat := #[]
  let mut known := #[]
  let limit := ((← IO.getEnv "IPSE_LIVE_STEPS").getD "384").toNat?.getD 0
  let config ← liveConfig decl lemmas
  let mut restart := none
  if (← IO.getEnv "IPSE_LIVE_RESUME") == some "1" then
    let some data ← live.load | throwError "missing live Lean checkpoint"
    let .arr #[.str "producer2", step, prevConfig, seen, agenda, .str map] := data
      | throwError "invalid live Lean checkpoint"
    unless config == prevConfig do throwError "changed live Lean producer environment"
    let count ← IO.ofExcept step.getNat?
    if count > limit then throwError "live Lean checkpoint exceeds step budget"
    let seen ← IO.ofExcept (fromJson? seen : Except String (Array Nat))
    restart := some (count, seen, agenda, map)
  if let some (count, seen, agenda, map) := restart then
    for _ in [:count] do
      let i :: rest := pending | throwError "changed live Lean producer prefix"
      (s, pending) ← advance s i rest lemmas
      known := available s known
    unless toJson pending == agenda && (← render s decl live.source) == map do
      throwError "changed live Lean producer prefix"
    steps := count
    unless seen.all (fun i => i > 0 && i < known.size && known[i]!.isSome) do
      throwError "invalid live Lean published goals"
    published := seen
    live.log s!"resumed expanded={steps} pending={pending}"
  else
    saveProducer live steps config published pending (← render s decl live.source)
  let stopAfterOffer := (← IO.getEnv "IPSE_LIVE_STOP_AFTER_OFFER") == some "1"
  known := available s known
  while !known[0]!.isSome do
    if mode == "produce" && !(stopAfterOffer && !published.isEmpty) then
      while true do
        let some goal ← tryPublish live s decl known published | break
        published := published.push goal
        let map ← render s decl live.source
        saveProducer live steps config published pending map
        if published.size != 1 then continue
        IO.FS.writeFile (root ++ ".prefix") map
        live.log s!"publication expanded={steps} pending={pending}"
        -- Pause at the first publication when directed by an orchestrator.
        if let some resumeFile ← IO.getEnv "IPSE_LIVE_CONTINUE" then
          let mut ready := false
          for _ in [:live.polls] do
            if ← System.FilePath.pathExists resumeFile then
              ready := true
              break
            IO.sleep 50
          unless ready do throwError "Ipse live producer timed out at publication"
        if stopAfterOffer then break
    if steps >= limit || (stopAfterOffer && !published.isEmpty) then break
    let i :: rest := pending | break
    (s, pending) ← advance s i rest lemmas
    steps := steps + 1
    known := available s known
  live.log s!"producer expanded={steps} nodes={s.tasks.size} pending={pending}"
  unless known[0]!.isSome do
    let map ← render s decl live.source
    IO.FS.writeFile (root ++ ".open") map
    saveProducer live steps config published pending map
    throwError "Ipse live producer root unresolved"
  return (s, known)

private def liveGraph (live : Live) (mode : String) (g : MVarId) (decl : Expr)
    (lemmas : Array Name) (root : String) : MetaM (Graph × Array (Option Nat)) := do
  if mode == "produce" || mode == "control-producer" then
    return ← producer live mode g decl lemmas root
  let mut s : Graph := ⟨#[g], #[]⟩
  unless ["consume", "replay"].contains mode do
    throwError "unknown live Lean mode"
  s ← expandAll s lemmas
  let initial ← render s decl live.source
  if mode == "replay" then
    unless (← IO.FS.readFile (root ++ ".waiting")) == initial do
      throwError "changed initial live waits"
  else
    IO.FS.writeFile (root ++ ".waiting") initial
  let result ← receive live ⟨s, available s, 0, 0, #[]⟩ lemmas decl initial (mode == "replay")
  return (result.graph, result.known)

private def solve (g : MVarId) (name : String) (lemmas : Array Name)
    (recordOnly := false) : MetaM Unit := g.withContext do
  let root := (← env "IPSE_OUT") ++ "/" ++ name
  let bin ← env "IPSE_BIN"
  let mode := (← IO.getEnv "IPSE_LIVE_MODE").getD ""
  let replayOnly := (← IO.getEnv "IPSE_REPLAY") == some "1" || mode == "replay"
  -- The opaque Horn graph is not the original theorem. Bind every local
  -- (including unused premises) in order and also compare the final derivation.
  let locals := (← getLCtx).getFVarIds.map mkFVar
  let decl ← mkForallFVars locals (← instantiateMVars (← g.getType))
    (usedLetOnly := false) (generalizeNondepLet := false)
  let file := (← IO.getEnv "IPSE_NET").getD ""
  unless file.isEmpty || mode.isEmpty do throwError "live Lean and network modes cannot be combined"
  let policy := (← IO.getEnv "IPSE_POLICY").getD "all"
  if !file.isEmpty && (← System.FilePath.pathExists file) then
    runTool (bin ++ "/network") #[file]
  let history ← readHistory file name policy
  let mut nodes := #[]
  let mut slots : Std.HashMap FVarId Nat := {}
  let mut s : Graph := ⟨#[g], #[]⟩
  let mut selected : Array (Option Nat) := #[]
  let live ← if mode.isEmpty then pure none else do
    let live : Live := {
      bin := ← env "IPSE_LIVE", db := ← env "IPSE_LIVE_DB", source := name,
      trace := root ++ (if mode == "replay" then ".live.replay" else ".live"),
      polls := ((← IO.getEnv "IPSE_LIVE_POLLS").getD "200").toNat?.getD 0}
    IO.FS.writeFile live.trace ""
    let (graph, known) ← liveGraph live mode g decl lemmas root
    s := graph
    selected := known
    pure (some live)
  let mut i := 0
  let mut report := s!"{name} {reprStr decl}\n"
  while i < s.tasks.size do
    if s.tasks.size > 384 then
      unless replayOnly do IO.FS.writeFile (root ++ ".overflow") report
      throwError "Ipse slice budget"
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
      let data ← IO.ofExcept (Portable.encodeGoal bound)
      let node := Json.arr #[.str "lean4", data, .str t.pretty, .arr scope]
      nodes := nodes.push node.compress
    if live.isNone then s ← expand s i lemmas history
    i := i+1
  for j in [:s.edges.size] do
    let e := s.edges[j]!
    if e.head == 0 && e.inputs.isEmpty then
      throwError "target already supplied as a fact"
    report := report ++ s!"R{j} {e.rule} {e.inputs} -> J{e.head}\n"
  let slice : Slice := {name, nodes, edges := s.edges.map (·.toArc)}
  if recordOnly then
    -- Recreate a survey's open slice without invoking the search executable.
    -- This path cannot close a goal, replay a tree, or publish an export.
    slice.record file
    return
  let q := root ++ ".question"
  let p := root ++ ".proof"
  let b := root ++ ".bundle"
  let snapshot := (← IO.getEnv "IPSE_SNAPSHOT").getD ""
  let fromNet := replayOnly && !snapshot.isEmpty
  if replayOnly && !fromNet then
    unless (← IO.FS.readFile q) == question s && (← IO.FS.readFile (root ++ ".map")) == report do
      throwError "changed obligations"
  else
    IO.FS.writeFile q (question s)
    IO.FS.writeFile (root ++ ".map") report
    if fromNet then
      IO.FS.writeFile p (← slice.recover file snapshot)
    else if live.isSome then
      unless selected[0]!.isSome do throwError "Ipse live search unresolved"
      let some chosen := proofTokens s selected 0 | throwError "Ipse live proof exceeds tree budget"
      IO.FS.writeFile p ("ipse1 proof\nterm " ++ String.intercalate " " chosen.toList ++ "\nend\n")
    else
      let r ← IO.Process.output {cmd := bin ++ "/prove", args := #[q,p]}
      if r.exitCode != 0 then
        if r.exitCode == 2 then slice.record file
        throwError "Ipse search failed: {r.stderr} {r.stdout}"
    runTool (bin ++ "/ipse") #["check",q,p,"--save",b]
  runTool (bin ++ "/ipse") #["replay",q,b]
  let head := "ipse1 bundle" ++ ((question s).drop "ipse1 question".length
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
      if e.head != 0 && !e.rule.startsWith "induct[" && !e.inputs.any (fun j =>
          path.any fun k => s.edges[k]!.head == j && !s.edges[k]!.inputs.isEmpty) then continue
      let sub ← instantiateMVars (mkMVar e.term)
      let (ty,f) ← extract s.tasks[e.head]! sub
      if e.head != 0 && (← isDefEqGuarded ty decl) then continue
      -- The Lean declaration can replay a polymorphic step locally. Do not
      -- offer it as a closed, monomorphic lemma to a different declaration.
      if ty.hasLevelParam || f.hasLevelParam then continue
      if interfaces.contains ty then continue
      interfaces := interfaces.push ty
      pubs := pubs.push (idx, ← publish ty f)
    let closed := {slice with tree := path, exports := pubs}
    closed.record file
    if fromNet then
      unless (← IO.FS.readFile snapshot).startsWith (← IO.FS.readFile file) do
        throwError "changed proof or exports"
    logInfo m!"network {name} offered={history.size} exported={pubs.size} used={uses}"
  if let some session := live then
    Portable.certify decl proof
    for tag in tokens do
      if tag.startsWith "@R" then
        if let some idx := (tag.drop 2).toString.toNat? then
          let e := s.edges[idx]!
          if let some via := e.via then session.log s!"used {via.edge} R{idx} J{e.head}"
  g.assign val
  logInfo m!"ipse {name} nodes={s.tasks.size} edges={s.edges.size} term_tokens={pos-1}"

def recordOpen (g : MVarId) (name : String) : MetaM Unit :=
  solve g name #[] (recordOnly := true)

elab "ipse_prove" rules:(ident)* : tactic => do
  let some decl ← Term.getDeclName? | throwError "expected a named declaration"
  let lemmas ← rules.mapM fun r => resolveGlobalConstNoOverload r
  liftMetaTactic fun g => do
    solve g decl.toString lemmas
    return []

end IpseBridge
