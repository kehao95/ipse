import MultisetPairs
import Portable

open Lean Meta IpseBridge

namespace SingleProof
set_option maxHeartbeats 4000000

/-- An occurrence in the expanded expression tree, independent of heap sharing. -/
partial def children : Expr → List Expr
  | .app f a => [f, a]
  | .lam _ t b _ | .forallE _ t b _ => [t, b]
  | .letE _ t v b _ => [t, v, b]
  | .mdata _ e | .proj _ _ e => [e]
  | _ => []

partial def nodes (e : Expr) : Nat :=
  1 + (children e).foldl (fun count child => count + nodes child) 0

partial def histogram (e : Expr) (table : Std.HashMap Expr Nat) : Std.HashMap Expr Nat :=
  let table := if e.isApp && !e.hasLooseBVars then
    table.insert e (table.getD e 0 + 1)
  else table
  (children e).foldl (fun t child => histogram child t) table

def factor (body : Expr) (index : Nat) (proofsOnly : Bool) : MetaM (Option Expr) := do
  let rank := (histogram body {}).toArray.filter (fun (_, count) => count > 1)
  let rank := rank.map fun (term, count) => (term, count, (nodes term - 1) * (count - 1))
  let rank := rank.qsort fun (_, _, a) (_, _, b) => a > b
  for (candidate, uses, saving) in rank do
    if saving ≤ 2 then break
    if proofsOnly && !(← isProof candidate) then continue
    let type ← inferType candidate
    let name := Name.mkSimple s!"shared{index}"
    let packed ← withLetDecl name type candidate fun localRef => do
      let remainder := body.replace (fun e => if e == candidate then some localRef else none)
      pure <| Expr.letE name type candidate (remainder.abstract #[localRef]) false
    if nodes packed >= nodes body then continue
    let expanded := packed.letBody!.instantiate1 packed.letValue!
    unless expanded == body do
      throwError "Expansion did not recover the input expression"
    logInfo m!"{name}: occurrences={uses}, proof={(← isProof candidate)}, nodes={nodes body} → {nodes packed}"
    logInfo m!"{name}: {← ppExpr candidate}"
    return some packed
  return none

def write (file : String) (type proof : Expr) : IO Nat := do
  let data := (Json.arr #[Portable.encode type, Portable.encode proof]).compress
  IO.FS.writeFile file data
  return data.utf8ByteSize

run_meta do
  let name := `SectionsAndComplements.Close.Gu.Order.pairs_cons
  let .thmInfo source ← getConstInfo name | throwError "Missing theorem {name}"
  Portable.certify source.type source.value
  let proofsOnly := (← IO.getEnv "IPSE_PROOFS_ONLY") == some "1"
  let mode := if proofsOnly then "proof-only" else "all-terms"
  let value ← lambdaTelescope source.value fun locals body => do
    let mut packed := body
    for i in [:12] do
      let some next ← factor packed i proofsOnly | break
      packed := next
    mkLambdaFVars locals packed
  unless nodes value < nodes source.value do throwError "No size reduction"
  Portable.certify source.type value
  let before ← write "original.json" source.type source.value
  let output := s!"{mode}.json"
  let after ← write output source.type value
  for file in ["original.json", output] do
    let text ← IO.FS.readFile file
    let .ok (.arr #[wireType, wireProof]) := Json.parse text | throwError "Invalid record {file}"
    let .ok type := Portable.decode wireType | throwError "Invalid type in {file}"
    let .ok proof := Portable.decode wireProof | throwError "Invalid proof in {file}"
    unless Portable.encode type == Portable.encode source.type do
      throwError "Statement changed in {file}"
    Portable.certify source.type proof
  logInfo m!"{name} ({mode}): tree nodes {nodes source.value} → {nodes value}; serialized bytes {before} → {after}"
end SingleProof
