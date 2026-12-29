import Ledger

/-! Local proposal rules. No new trusted rule: the bridge records a new
intermediate goal, all its inputs and the ordinary Lean term using them. -/
open Lean Meta
namespace IpseBridge.Generation

def enabled : IO Bool := do return (← IO.getEnv "IPSE_GENERATION") == some "1"

/-- Select only eliminators for recursive evidence, and introductions for
the type actually requested. No enumeration of theorems in the environment. -/
def rules (root : Bool) (target : Expr) (hs : Array Expr) : MetaM (Array Name) := do
  let mut found := #[]
  if root then
    for h in hs do
      let some n := (← whnf (← inferType h)).getAppFn.constName? | continue
      let some (.inductInfo iv) := (← getEnv).find? n | continue
      if iv.isRec && iv.all.length == 1 && !found.contains (mkRecName n) then
        found := found.push (mkRecName n)
  if let some n := target.getAppFn.constName? then
    if let some (.inductInfo iv) := (← getEnv).find? n then
      if iv.isRec then found := found ++ iv.ctors.toArray
  return found

-- A request is a predicate on the same, strictly smaller argument.
-- Each input position refers to an index, so repeated uses share a proof.
structure Step where
  law : Expr
  inputs : Array Nat
  deriving Inhabited

structure Family where
  members : Array Expr
  steps : Array Step
  motive : Expr
  focus : Nat
  deriving Inhabited

private def indexOf? (ps : Array Expr) (p : Expr) : MetaM (Option Nat) := do
  for q in ps, i in [:ps.size] do
    if ← isDefEqGuarded p q then return some i
  return none

-- Match the desired successor against a local step. Reject same-age
-- cycles: if the requested predecessor grows with each match, stop the
-- proposal rather than assuming any of the generated propositions.
private def matchStep (p h : Expr) : MetaM (Option (Array Expr)) := do
  let t ← inferType h
  unless t.isForall do return none
  unless (← isDefEqGuarded t.bindingDomain! (mkConst ``Nat)) do return none
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let mut out := t.bindingBody!.instantiate1 k
    let mut children := #[]
    while out.isArrow do
      let a := out.bindingDomain!
      unless a.containsFVar k.fvarId! && (← isProp a) do return none
      children := children.push (← mkLambdaFVars #[k] a)
      out := out.bindingBody!.instantiate1 (mkConst ``True.intro)
    let expected := mkApp p (mkApp (mkConst ``Nat.succ) k)
    if children.isEmpty || !(← isDefEqGuarded out expected) then return none
    return some children

private def pack (xs : Array Expr) (proof : Bool) : MetaM Expr := do
  let mut acc := xs.back!
  for x in xs.pop.reverse do
    acc ← if proof then mkAppM ``And.intro #[x,acc] else pure (mkApp2 (mkConst ``And) x acc)
  return acc

private def select (h : Expr) (i count : Nat) : MetaM Expr := do
  let mut v := h
  for _ in [:i] do v ← mkAppM ``And.right #[v]
  if i+1 < count then v ← mkAppM ``And.left #[v]
  return v

-- The frontier starts at just one predicate, not a supplied invariant.
private def close (p : Expr) (hs : Array Expr) : MetaM (Option Family) := do
  let mut ps := #[p]
  let mut steps := #[]
  while steps.size < ps.size do
    let mut matched := false
    for h in hs do
      let some needed ← matchStep ps[steps.size]! h | continue
      let mut fields := #[]
      for q in needed do
        let j ← indexOf? ps q
        fields := fields.push (j.getD ps.size)
        if j.isNone then ps := ps.push q
      if ps.size > 24 then return none
      steps := steps.push (Step.mk h fields)
      matched := true
      break
    unless matched do return none
  -- Use the order of local laws, independent of which waiting goal
  -- started the traversal. Equal families now intern at the same node.
  let order := (Array.range ps.size).insertionSort fun i j =>
    hs.idxOf steps[i]!.law < hs.idxOf steps[j]!.law
  let members := order.map (fun i => ps[i]!)
  let aligned := order.map fun i =>
    {steps[i]! with inputs := steps[i]!.inputs.map (fun j => order.idxOf j)}
  let motive ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let ty ← pack (members.map fun q => (mkApp q n).headBeta) false
    mkLambdaFVars #[n] ty
  return some ⟨members,aligned,motive,order.idxOf 0⟩

def discover (t : Expr) (hs : Array Expr) : MetaM (Option Family) := do
  unless t.isForall do return none
  unless (← isDefEqGuarded t.bindingDomain! (mkConst ``Nat)) &&
      t.bindingBody!.hasLooseBVar 0 do return none
  close (mkLambda `n .default t.bindingDomain! t.bindingBody!) hs

-- Ask for the whole family before allowing a projection at any one use.
def request (f : Family) (g : MVarId) : MetaM (List MVarId) := do
  let ty := mkForall `n .default (mkConst ``Nat) (mkApp f.motive (mkBVar 0)).headBeta
  let whole ← mkFreshExprSyntheticOpaqueMVar ty
  let term ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkLambdaFVars #[n] (← select (mkApp whole n) f.focus f.members.size)
  g.assign term
  return [whole.mvarId!]

def induction (f : Family) (g : MVarId) : MetaM (List MVarId) := do
  let mut bases := #[]
  let mut laws := #[]
  for p in f.members, s in f.steps do
    bases := bases.push (← mkFreshExprSyntheticOpaqueMVar (mkApp p (mkNatLit 0)).headBeta)
    laws := laws.push (← mkFreshExprSyntheticOpaqueMVar (← inferType s.law))
  let step ← withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `ih (mkApp f.motive n) fun ih => do
      let mut outputs := #[]
      for s in f.steps, law in laws do
        let args ← s.inputs.mapM fun i => select ih i f.members.size
        outputs := outputs.push (mkAppN (mkApp law n) args)
      mkLambdaFVars #[n,ih] (← pack outputs true)
  let term := mkApp3 (mkConst ``Nat.rec [.zero]) f.motive (← pack bases true) step
  g.assign term
  return (bases ++ laws).toList.map (·.mvarId!)

def canProject (item : Lemma) : Bool := Id.run do
  let mut ty := item.ty
  let mut indexed := false
  while ty.isForall do
    indexed := ty.bindingDomain!.isConstOf ``Nat
    ty := ty.bindingBody!
  return indexed && ty.isAppOf ``And && ty.hasLooseBVar 0

-- Projection is derived from the offered proof, not an extra fact.
def projections (item : Lemma) : MetaM (Array Lemma) := do
  unless item.ty.getForallBody.isAppOf ``And do return #[]
  forallTelescope item.ty fun xs ty => do
    let mut pieces := #[]
    let mut rest := ty
    let mut value := mkAppN item.proof xs
    while rest.isAppOf ``And do
      let left ← mkAppM ``And.left #[value]
      pieces := pieces.push left
      value ← mkAppM ``And.right #[value]
      rest := rest.appArg!
    pieces := pieces.push value
    pieces.mapM fun x => do
      let proof ← mkLambdaFVars xs x
      return {item with proof, ty := ← inferType proof}
end IpseBridge.Generation
