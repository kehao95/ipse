import Donor
import Ledger
open Lean Meta HorosBridge

/- Read kernel terms, not tactic text. This example indexes proof applications
   under lambdas. It makes no claim about arbitrary Lean terms or tactic traces. -/
structure Fragment where
  path : Array Nat
  ty : Expr
  proof : Expr

partial def fragments (e : Expr) (path : Array Nat := #[]) : MetaM (Array Fragment) := do
  lambdaTelescope e.consumeMData fun _ body => do
    let body := body.consumeMData
    unless body.isApp && (← isProof body) do return #[]
    let locals := (← getLCtx).getFVarIds.map mkFVar
    let f ← mkLambdaFVars locals body (usedOnly := true) (generalizeNondepLet := false)
    let mut out := #[Fragment.mk path (← inferType f) f]
    for a in body.getAppArgs, i in [:body.getAppNumArgs] do
      if ← isProof a then out := out ++ (← fragments a (path.push i))
    return out

run_meta do
  let .thmInfo src ← getConstInfo ``Horos.Discovery.Offers.mono | throwError "missing proof"
  Portable.certify src.type src.value
  let cuts ← fragments src.value
  let mut s : Slice := { name := src.name.toString, nodes := #[], edges := #[] }
  for c in cuts, i in [:cuts.size] do
    let mut children := #[]
    for d in cuts, k in [:cuts.size] do
      if d.path.size == c.path.size + 1 && d.path.pop == c.path then children := children.push k
    let node := Json.arr #[.str "lean4", Portable.encode c.ty, .str (← ppExpr c.ty).pretty, .arr #[]]
    let arc : Arc := {head := i, inputs := children, rule := s!"application@{c.path}"}
    s := {s with nodes := s.nodes.push node.compress, edges := s.edges.push arc,
                 tree := s.tree.push i, exports := s.exports.push (i, ← publish c.ty c.proof)}
  s.record "donor.horos"
