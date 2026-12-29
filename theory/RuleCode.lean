import Signature
import BindingCode

/-! Compile the L1 raw rules, not the proof predicate. The compiler enumerates
    finite assignments to schema parameters. It knows no target or proof. -/
namespace Ipse.Universal.LF
open Calculus Term Judgment Primrec Generation

variable {α : Type} [Primcodable α]
private theorem pack {f : α → Sig} {y : α → Shape} (hf : Primrec f) (hy : Primrec y) :
    Primrec fun r => judgmentEquiv.symm (f r,y r) := by
  rw [← Primrec.encode_iff]
  change Primrec fun r => Encodable.encode (judgmentEquiv (judgmentEquiv.symm (f r,y r)))
  simp only [Equiv.apply_symm_apply]
  exact Primrec.encode.comp (hf.pair hy)

private theorem pValid {s : α → Sig} (hs : Primrec s) : Primrec fun r => valid (s r) :=
  pack hs (const (Sum.inl () : Shape))
private theorem pContext {s : α → Sig} {g : α → Ctx} (hs : Primrec s) (hg : Primrec g) :
    Primrec fun r => context (s r) (g r) :=
  pack hs (sumInr.comp (sumInl.comp hg))
private theorem pEqual {s : α → Sig} {a b : α → Term} (hs : Primrec s)
    (ha : Primrec a) (hb : Primrec b) : Primrec fun r => equal (s r) (a r) (b r) :=
  pack hs (sumInr.comp (sumInr.comp (sumInl.comp (ha.pair hb))))
private theorem pHas {s : α → Sig} {g : α → Ctx} {a b : α → Term}
    (hs : Primrec s) (hg : Primrec g) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun r => has (s r) (g r) (a r) (b r) :=
  pack hs (sumInr.comp (sumInr.comp (sumInr.comp (sumInl.comp (hg.pair (ha.pair hb))))))
private theorem pAnswer {s : α → Sig} {g : α → Ctx} {a b : α → Term}
    (hs : Primrec s) (hg : Primrec g) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun r => answer (s r) (g r) (a r) (b r) :=
  pack hs (sumInr.comp (sumInr.comp (sumInr.comp (sumInr.comp (hg.pair (ha.pair hb))))))
private theorem pDecl {a : α → Term} {t : α → Option Term} (ha : Primrec a) (ht : Primrec t) :
    Primrec fun r => Decl.mk (a r) (t r) :=
  encode_iff.mp ((Primrec.encode (α := Term × Option Term)).comp (ha.pair ht))
private theorem pEmit {xs : α → List Judgment} {y : α → Judgment}
    (hx : Primrec xs) (hy : Primrec y) : Primrec fun r => emit (xs r) (y r) :=
  option_some.comp (encode_iff.mp ((Primrec.encode (α := Unit × List Judgment × Judgment)).comp ((const ()).pair (hx.pair hy))))
private theorem pLevel {k : α → Term} (hk : Primrec k) : PrimrecPred fun r => level (k r) :=
  (Primrec.eq.comp hk (const type)).or (Primrec.eq.comp hk (const kind))

private theorem pTy : Primrec Decl.ty := by
  have h : Primrec declEquiv := encode_iff.mp (Primrec.encode (α := Decl))
  exact fst.comp h

private theorem pPlug {a b : α → Term} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun r => plug (a r) 0 (b r) := pr_plug.comp (ha.pair ((const 0).pair hb))

private theorem pLift {a : α → Term} {i : α → ℕ} (hi : Primrec i) (ha : Primrec a) :
    Primrec fun r => lift (i r + 1) 0 (a r) :=
  pr_lift.comp ((succ.comp hi).pair ((const 0).pair ha))


/-- Instantiate every schema once per assignment. The checks below
    follow the syntax of `raw`, including all of its side conditions. -/
def rows (p : Params) := (templates p).map raw

theorem pr_rows : Primrec rows := by
  have s : Primrec (fun p : Params => p.1) := fst
  have g : Primrec (fun p : Params => p.2.1) := fst.comp snd
  have a : Primrec (fun p : Params => p.2.2.1) := fst.comp (snd.comp snd)
  have b : Primrec (fun p : Params => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have tail : Primrec (fun p : Params => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have t := fst.comp tail
  have u := fst.comp (snd.comp tail)
  have i := fst.comp (snd.comp (snd.comp tail))
  have d := snd.comp (snd.comp (snd.comp tail))
  have z : Primrec (fun _ : Params => ([] : Ctx)) := const []
  have top : Primrec (fun _ : Params => type) := const _
  have v := pValid s
  have ctx := pContext s g
  have ag := list_cons.comp a g
  have r := pEqual s a b
  have w := pEqual s t u
  have nil : Primrec (fun _ : Params => ([] : List Judgment)) := const []
  have no : Primrec (fun _ : Params => (none : Option Instance)) := const _
  let one {x y : Params → Judgment} (hx : Primrec x) (hy : Primrec y) :=
    pEmit (list_cons.comp hx nil) hy
  let two {x y z : Params → Judgment} (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) :=
    pEmit (list_cons.comp hx (list_cons.comp hy nil)) hz
  have decl := pDecl a (const none)
  have body := pDecl a (option_some.comp t)
  change Primrec (fun p => rows p)
  simp only [rows,templates,List.map_cons,List.map_nil,raw,L2.emit,L2.edge,
    apply_dite,Option.map_some,Option.map_none]
  exact
    list_cons.comp (Primrec.ite (pLevel b)
      (one (pHas s z a b) (pValid (list_concat.comp s decl))) no) <|
    list_cons.comp (Primrec.ite (pLevel b)
      (two (pHas s z a b) (pHas s z t a) (pValid (list_concat.comp s body))) no) <|
    list_cons.comp (one v (pContext s z)) <|
    list_cons.comp (one (pHas s g a top) (pContext s ag)) <|
    list_cons.comp (one v (pEqual s a a)) <|
    list_cons.comp (one r (pEqual s b a)) <|
    list_cons.comp (two r (pEqual s b t) (pEqual s a t)) <|
    list_cons.comp (one v (pEqual s (pr_app.comp (pr_lam.comp a t) u) (pPlug u t))) <|
    list_cons.comp (Primrec.ite (Primrec.eq.comp (list_getElem?.comp s i)
      (option_some.comp body)) (one v (pEqual s (pr_con.comp i) t)) no) <|
    list_cons.comp (two r w (pEqual s (pr_pi.comp a t) (pr_pi.comp b u))) <|
    list_cons.comp (two r w (pEqual s (pr_lam.comp a t) (pr_lam.comp b u))) <|
    list_cons.comp (two r w (pEqual s (pr_app.comp a t) (pr_app.comp b u))) <|
    list_cons.comp (one ctx (pHas s g top (const kind))) <|
    list_cons.comp (Primrec.ite (Primrec.eq.comp (list_getElem?.comp g i)
      (option_some.comp a)) (one ctx (pHas s g (pr_var.comp i) (pLift i a))) no) <|
    list_cons.comp (Primrec.ite (Primrec.eq.comp (list_getElem?.comp s i)
      (option_some.comp d)) (one ctx (pHas s g (pr_con.comp i) (pTy.comp d))) no) <|
    list_cons.comp (Primrec.ite (pLevel t)
      (two (pHas s g a top) (pHas s ag b t) (pHas s g (pr_pi.comp a b) t)) no) <|
    list_cons.comp (Primrec.ite (pLevel t) (two (pHas s g (pr_pi.comp a b) t)
      (pHas s ag u b) (pHas s g (pr_lam.comp a u) (pr_pi.comp a b))) no) <|
    list_cons.comp (two (pHas s g t (pr_pi.comp a b)) (pHas s g u a)
      (pHas s g (pr_app.comp t u) (pPlug u b))) <|
    list_cons.comp (Primrec.ite (pLevel u) (pEmit
      (list_cons.comp (pHas s g t a) (list_cons.comp (pHas s g b u) (list_cons.comp r nil)))
      (pHas s g t b)) no) <|
    list_cons.comp (two (pHas s g a top) (pHas s g b a) (pAnswer s g b a)) (const [])

/-- Give a single index to the template and the finite parameter assignment.
    Malformed indices and false side conditions produce no step. -/
def candidate (n : ℕ) : Option Instance :=
  (Encodable.decode n.unpair.1).bind (fun p => (rows p).getD n.unpair.2 none)

theorem pr_candidate : Primrec candidate :=
  option_bind (Primrec.decode.comp (fst.comp unpair))
    (to₂ ((list_getD none).comp (pr_rows.comp snd) (snd.comp (unpair.comp fst))))

/-- Pointwise equality, including failure on bad codes. -/
theorem candidate_eq (n : ℕ) :
    candidate n = (Encodable.decode n).bind raw := by
  change candidate n = ((Encodable.decode n : Option (Params × ℕ)).bind
    fun p => (templates p.1)[p.2]?).bind raw
  rw [Encodable.decode_prod_val,Encodable.decode_nat]
  unfold candidate
  cases (Encodable.decode n.unpair.1 : Option Params) with
  | none => rfl
  | some p =>
    change (rows p).getD n.unpair.2 none = (templates p)[n.unpair.2]?.bind raw
    rw [List.getD_eq_getElem?_getD,rows,List.getElem?_map]
    cases (templates p)[n.unpair.2]? <;> rfl

theorem pr_sig : Primrec Judgment.signature := by
  have h : Primrec judgmentEquiv := encode_iff.mp (Primrec.encode (α := Judgment))
  exact (fst.comp h).of_eq fun j => by cases j <;> rfl

theorem pr_fields : Primrec fun e : Instance => (e.kind,e.inputs,e.output) :=
  encode_iff.mp (Primrec.encode (α := Instance))

theorem pr_prefix : PrimrecRel (fun s t : Sig => s <+: t) :=
  (Primrec.eq.comp fst (list_take.comp (list_length.comp fst) snd)).of_eq
    fun _ => List.prefix_iff_eq_take.symm

/-- The same enumeration as the direct L1 presentation, on every index. -/
theorem pr_offers : Primrec₂ offers := by
  have out : Primrec (fun e : Instance => e.output) := snd.comp (snd.comp pr_fields)
  have guard : Primrec₂ fun a : (Sig × ℕ) × ℕ => fun e : Instance =>
      if e.output.signature <+: a.1.1 then some e else none :=
    to₂ (Primrec.ite (pr_prefix.comp (pr_sig.comp (out.comp snd))
      (fst.comp (fst.comp fst))) (option_some.comp snd) (const none))
  refine (to₂ (nat_casesOn snd (const (emit [] (.valid [])))
    (to₂ (option_bind (pr_candidate.comp snd) guard)))).of_eq ?_
  intro s n
  cases n with
  | zero => rfl
  | succ i => simp only [offers,Option.bind_eq_bind,candidate_eq,Option.bind_assoc]

end Ipse.Universal.LF
