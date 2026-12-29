import Bridge

open Lean Meta IpseBridge
namespace GlnProbe
set_option maxHeartbeats 3000000

partial def children : Expr → List Expr
  | .app f a => [f, a]
  | .lam _ t b _ | .forallE _ t b _ => [t, b]
  | .letE _ t v b _ => [t, v, b]
  | .mdata _ e | .proj _ _ e => [e]
  | _ => []

partial def nodes (e : Expr) : Nat :=
  1 + (children e).foldl (fun count x => count + nodes x) 0

def rules (proof : Expr) (limit : Nat) : MetaM (Array Name) := do
  let names := proof.getUsedConstants
  let env ← getEnv
  return (names.filter fun name => match env.find? name with
    | some (.thmInfo _) => !([``propext, ``Classical.choice].contains name)
    | _ => false).extract 0 limit

def proveType (name : String) (type : Expr) (hints : Array Name) : MetaM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar type
  IpseBridge.solve g.mvarId! name hints
  instantiateMVars g

partial def treeRoots (body : Expr) (seen : Array Expr) (depth : Nat) : Array Expr :=
  if depth == 0 || seen.size >= 96 then seen
  else
    let next := if body.isApp && !body.hasLooseBVars && !seen.contains body then seen.push body else seen
    (children body).foldl (fun acc x => treeRoots x acc (depth-1)) next

def cuts (target : Name) (type proof : Expr) : MetaM Unit := do
  lambdaTelescope proof fun locals body => do
    let mut candidates : Array (Expr × Expr × Array Name × Nat) := #[]
    for term in treeRoots body #[] 8 do
      if term == body then continue
      let size := nodes term
      if size < 65 || size > 1500 then continue
      let ty ← inferType term
      unless ← isProp ty do continue
      let hint ← rules term 7
      if hint.size < 2 || candidates.any (fun (_, t, _, _) => t == ty) then continue
      candidates := candidates.push (term, ty, hint, size)
    let choices := candidates.qsort fun (_, _, _, a) (_, _, _, b) => a < b
    IO.println s!"CUT_MENU {target} size={choices.size}"
    for (term, ty, hint, initial) in choices.extract 0 2, i in [:2] do
      let state ← saveState
      try
        let proposed ← proveType s!"cut{i}" ty hint
        let replaced := body.replace fun candidate =>
          if candidate == term then some proposed else none
        let rebuilt ← mkLambdaFVars locals replaced
        Portable.certify type rebuilt
        IO.println s!"CUT_OK {target} cut{i} cut_nodes={initial}/{nodes proposed} whole_nodes={nodes proof}/{nodes rebuilt}"
      catch e =>
        IO.println s!"CUT_UNRESOLVED {target} cut{i} {← e.toMessageData.toString}"
      state.restore

def run (name : Name) (mode : String) : MetaM Unit := do
  let .thmInfo source ← getConstInfo name | throwError "not a theorem"
  let levels := source.levelParams.map fun _ => Level.zero
  let type := source.type.instantiateLevelParams source.levelParams levels
  let proof := source.value.instantiateLevelParams source.levelParams levels
  Portable.certify type proof
  if mode == "cut" then
    cuts name type proof
  else
    let hints ← if mode == "hints" then rules proof 8 else pure #[]
    logInfo m!"TARGET {name} mode={mode} nodes={nodes proof} hints={hints.toList}"
    let state ← saveState
    try
      let derived ← proveType mode type hints
      Portable.certify type derived
      let axiomsOf (t : Expr) : MetaM (List Name) := do
        let mut seen : List Name := []
        for n in (type.getUsedConstants ++ t.getUsedConstants) do
          for a in ← collectAxioms n do
            if !seen.contains a then seen := a :: seen
        return seen.mergeSort (fun a b => Name.quickCmp a b != .gt)
      let before ← axiomsOf proof
      let after ← axiomsOf derived
      unless after.all before.contains do throwError "new axiom dependency"
      let rendered ← ppExpr derived
      IO.FS.writeFile ((← IO.getEnv "IPSE_OUT").getD "." ++ "/derived.txt") rendered.pretty
      IO.println s!"FULL_OK {name} mode={mode} nodes={nodes proof}/{nodes derived} same_axioms={before == after}"
    catch e =>
      IO.println s!"FULL_UNRESOLVED {name} mode={mode} {← e.toMessageData.toString}"
    state.restore
end GlnProbe
