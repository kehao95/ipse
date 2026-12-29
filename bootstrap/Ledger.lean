import Portable

/-! A slice has local node numbers. A bridge between slices identifies an
export by (slice, edge), never by a printed theorem name or local J number.
Only the adapter interprets payloads. The native reader checks the skeleton. -/
open Lean Meta
namespace HorosBridge

structure Origin where
  slice : Nat
  edge : Nat
  deriving Inhabited, BEq

def Origin.key (a : Origin) := s!"{a.slice}/{a.edge}"

structure Arc where
  head : Nat
  inputs : Array Nat
  rule : String
  via : Option Origin := none
  deriving Inhabited

structure Slice where
  name : String
  nodes : Array String
  edges : Array Arc
  tree : Array Nat := #[]
  exports : Array (Nat × Json) := #[]

def Slice.header (s : Slice) : String := Id.run do
  let mut lines := #[s!"slice {s.nodes.size} {toJson s.name |>.compress}"]
  for n in s.nodes do lines := lines.push ("node " ++ n)
  for e in s.edges do
    let args := e.inputs.foldl (fun a i => a ++ s!"{i} ") ""
    let src := e.via.map Origin.key |>.getD "-"
    lines := lines.push s!"edge {e.head} {e.inputs.size} {args}{src} {(toJson e.rule).compress}"
  return String.intercalate "\n" lines.toList ++ "\n"

def Slice.text (s : Slice) : String := Id.run do
  let mut lines := #[if s.tree.isEmpty then "open" else
    "tree " ++ String.intercalate " " (s.tree.toList.map toString)]
  for (i, data) in s.exports do lines := lines.push s!"export {i} {data.compress}"
  return s.header ++ String.intercalate "\n" lines.toList ++ "\nend\n"

def Slice.record (s : Slice) (file : String) : IO Unit := do
  if file.isEmpty then return
  let header := if ← System.FilePath.pathExists file then "" else "horos1 network\n"
  IO.FS.withFile file .append fun out => out.putStr (header ++ s.text)

-- Rebuild the native proof solely from the selected steps. The caller
-- checks the entire regenerated slice, including its exports, after replay.
def Slice.recover (s : Slice) (file snapshot : String) : IO String := do
  let prev ← if ← System.FilePath.pathExists file then IO.FS.readFile file else pure "horos1 network\n"
  let text ← IO.FS.readFile snapshot
  let pattern := prev ++ s.header ++ "tree "
  unless text.startsWith pattern do throw <| IO.userError s!"changed obligations at {s.name}"
  let ids := ((text.drop pattern.length).takeWhile (· != '\n')).toString.splitOn " "
  let mut term := ""
  for id in ids do
    let some idx := id.toNat? | throw <| IO.userError "bad edge number"
    let some arc := s.edges[idx]? | throw <| IO.userError "no such edge"
    for _ in [:arc.inputs.size] do term := term ++ "A "
    term := term ++ s!"@R{idx} "
  return "horos1 proof\nterm " ++ term.trimAscii.toString ++ "\nend\n"

structure Lemma where
  origin : Origin
  ty : Expr
  proof : Expr
  deriving Inhabited

-- Close only the support of this subproof. In particular an induction
-- hypothesis becomes an explicit premise, never a new axiom.
def extract (goal : MVarId) (proof : Expr) : MetaM (Expr × Expr) := goal.withContext do
  let locals := (← getLCtx).getFVarIds.map mkFVar
  let f ← mkLambdaFVars locals proof (usedOnly := true) (generalizeNondepLet := false)
  let ty ← instantiateMVars (← inferType f)
  return (ty, f)

def publish (ty f : Expr) : MetaM Json := do
  Portable.certify ty f
  return .arr #[.str "lean4", Portable.encode ty, Portable.encode f, .str (← ppExpr ty).pretty]

-- The native reader validates the complete network before this projection.
-- Only proven exports are indexed. A missing import makes a rule unavailable.
def readHistory (file name mode : String) : MetaM (Array Lemma) := do
  unless ["none", "roots", "parts", "all"].contains mode do throwError "unknown reuse policy"
  if file.isEmpty || mode == "none" || !(← System.FilePath.pathExists file) then return #[]
  let mut count := 0
  let mut skip := false
  let mut root := none
  let mut result := #[]
  for line in ← IO.FS.lines file do
    if line.startsWith "slice " then
      count := count + 1
      skip := line.endsWith (" " ++ (toJson name).compress)
    else if line.startsWith "tree " then
      root := (line.splitOn " ")[1]!.toNat?
    else if !skip && line.startsWith "export " then
      let ix := (line.drop 7).takeWhile (· != ' ') |>.toString
      let some i := ix.toNat? | throwError "invalid export"
      if mode == "roots" && some i != root || mode == "parts" && some i == root then continue
      let json ← IO.ofExcept (Json.parse (line.drop (8 + ix.length)).toString)
      let .arr #[.str "lean4", sig, body, _] := json | continue
      let ty ← IO.ofExcept (Portable.decode sig)
      let f ← IO.ofExcept (Portable.decode body)
      let env ← getEnv
      if !(ty.getUsedConstants ++ f.getUsedConstants).all env.contains then continue
      Portable.certify ty f
      result := result.push (⟨⟨count-1, i⟩, ty, f⟩ : Lemma)
  return result

-- A rule can be instantiated from its conclusion, or from one matching
-- local premise first. Bind all data variables consistently before exporting
-- the residual obligations. A premise is discharged only by a local proof.
def anchors (rule : Lemma) : MetaM (Array Nat) := do
  let (xs, _, _) ← forallMetaTelescope rule.ty
  let mut slots := #[]
  for x in xs, i in [:xs.size] do
    if ← isProp (← inferType x) then slots := slots.push i
  return slots

def resume (rule : Lemma) (pin : Option (Nat × Expr)) (g : MVarId) :
    MetaM (List MVarId) := do
  let (xs, _, result) ← forallMetaTelescope rule.ty
  if let some (i, h) := pin then
    unless ← isDefEq (← inferType xs[i]!) (← inferType h) do failure
    xs[i]!.mvarId!.assign h
  unless ← isDefEq result (← g.getType) do failure
  let mut next := #[]
  for x in xs do
    if ← x.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType x)
    if t.hasMVar || !(← isProp t) then failure
    let hole ← mkFreshExprSyntheticOpaqueMVar t
    x.mvarId!.assign hole
    next := next.push hole.mvarId!
  if next.isEmpty then failure
  g.assign (← instantiateMVars (mkAppN rule.proof xs))
  return next.toList

end HorosBridge
