import Lean
open Lean Meta
namespace IpseBridge.Portable

-- Preserve numeric *and* string components of names; Name.toString is not injective.
private def key : Name → Json
  | .anonymous => .null
  | .num p n => .arr #[key p, toJson n]
  | .str p s => .arr #[key p, .str s]

private partial def unkey : Json → Except String Name
  | .null => pure .anonymous
  | .arr #[p, .str s] => return .str (← unkey p) s
  | .arr #[p, n] => return .num (← unkey p) (← n.getNat?)
  | _ => throw "bad name"

-- A question may refer to the surrounding declaration's universe parameters.
-- Their names and sharing survive replay. Exports must still pass closed below.
private def encL : Level → Json
  | .zero => .null
  | .succ l => .arr #[.str "s", encL l]
  | .max u v => .arr #[.str "m", encL u, encL v]
  | .imax u v => .arr #[.str "i", encL u, encL v]
  | .param n => .arr #[.str "p", key n]
  | _ => .str "open"

private partial def decL : Json → Except String Level
  | .null => pure .zero
  | .arr #[.str "s", l] => return .succ (← decL l)
  | .arr #[.str "m", l, r] => return .max (← decL l) (← decL r)
  | .arr #[.str "i", l, r] => return .imax (← decL l) (← decL r)
  | .arr #[.str "p", n] => return .param (← unkey n)
  | _ => throw "bad universe"

private def bi := #[BinderInfo.default, .implicit, .strictImplicit, .instImplicit]
private def info (n : Json) : Except String BinderInfo := do
  let some b := bi[← n.getNat?]? | throw "bad binder"
  return b

def encode : Expr → Json
  | .bvar n => .arr #[.str "b", toJson n]
  | .sort l => .arr #[.str "s", encL l]
  | .const n ls => .arr #[.str "c", key n, .arr (ls.toArray.map encL)]
  | .app f x => .arr #[.str "a", encode f, encode x]
  | .lam n t b i => .arr #[.str "l", key n, encode t, encode b, toJson (bi.idxOf i)]
  | .forallE n t b i => .arr #[.str "f", key n, encode t, encode b, toJson (bi.idxOf i)]
  | .letE n t v b d => .arr #[.str "e", key n, encode t, encode v, encode b, .bool d]
  | .lit (.strVal s) => .str s
  | .lit (.natVal n) => toJson n
  | .proj n i b => .arr #[.str "p", key n, toJson i, encode b]
  | .mdata _ b => encode b
  | _ => .null

private partial def dec : Json → Except String Expr
  | .arr #[.str "b", n] => return .bvar (← n.getNat?)
  | .arr #[.str "s", l] => return .sort (← decL l)
  | .arr #[.str "c", n, .arr ls] => return .const (← unkey n) (← ls.toList.mapM decL)
  | .arr #[.str "a", f, x] => return .app (← dec f) (← dec x)
  | .arr #[.str "l", n, t, b, i] => return .lam (← unkey n) (← dec t) (← dec b) (← info i)
  | .arr #[.str "f", n, t, b, i] => return .forallE (← unkey n) (← dec t) (← dec b) (← info i)
  | .arr #[.str "e", n, t, v, b, .bool d] => return .letE (← unkey n) (← dec t) (← dec v) (← dec b) d
  | .str s => pure (.lit (.strVal s))
  | j@(.num _) => return .lit (.natVal (← j.getNat?))
  | .arr #[.str "p", n, i, b] => return .proj (← unkey n) (← i.getNat?) (← dec b)
  | _ => throw "bad expression"

private def closed (e : Expr) : Bool :=
  !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && !e.hasLevelParam && !e.hasLevelMVar

-- Only serialize the local goal. Never accept a file as a source of new parameters.
def encodeGoal (goal : Expr) : Except String Json := do
  let data := encode goal
  let e ← dec data
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then throw "open goal"
  return data

def decode (j : Json) : Except String Expr := do
  let e ← dec j
  unless closed e do throw "open expression"
  return e

-- Check a fresh theorem in a *discarded* kernel environment. Do not inherit
-- debug.skipKernelTC and never install a declaration supplied by a file.
def certify (type value : Expr) : MetaM Unit := do
  unless closed type && closed value do throwError "open declaration"
  let name ← mkFreshUserName `candidate
  let d := Declaration.thmDecl {name, levelParams := [], type, value}
  unless ((← getEnv).toKernelEnv.addDeclCore 200000000 4096 d none).isOk do
    throwError "rejected by Lean kernel"
  for n in type.getUsedConstants ++ value.getUsedConstants do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax}"

end IpseBridge.Portable
