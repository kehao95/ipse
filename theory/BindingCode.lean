import SyntaxCode

/-! Primitive recursion under binders. The recursion measure ignores
    the changing cutoff and follows the code of the actual subtree. -/
namespace Ipse.Calculus.Term
open Primrec

theorem pr_number : Primrec number := Primrec.encode
theorem pr_read : Primrec read := Primrec.ofNat Term

private theorem binary_code (f : Term → Term → Term) (k : ℕ)
    (h : ∀ a b, number (f a b) = 5 * a.number.pair b.number + k) : Primrec₂ f :=
  Primrec₂.encode_iff.mp (to₂
    ((nat_add.comp (nat_mul.comp (const 5)
      (Primrec₂.natPair.comp (pr_number.comp fst) (pr_number.comp snd)))
      (const k)).of_eq fun p => (h p.1 p.2).symm))

theorem pr_pi : Primrec₂ pi := binary_code pi 4 (fun _ _ => rfl)
theorem pr_lam : Primrec₂ lam := binary_code lam 5 (fun _ _ => rfl)
theorem pr_app : Primrec₂ app := binary_code app 6 (fun _ _ => rfl)
theorem pr_var : Primrec var :=
  encode_iff.mp (nat_add.comp (nat_mul.comp (const 5) Primrec.id) (const 2))
theorem pr_con : Primrec con :=
  encode_iff.mp (nat_add.comp (nat_mul.comp (const 5) Primrec.id) (const 3))

private def tag : Term → ℕ
  | .type => 0 | .kind => 1 | .var _ => 2 | .con _ => 3
  | .pi .. => 4 | .lam .. => 5 | .app .. => 6
private def arg : Term → ℕ
  | .type | .kind => 0
  | .var i | .con i => i
  | .pi a b | .lam a b | .app a b => a.number.pair b.number

private theorem pr_tag : Primrec tag := by
  refine (Primrec.ite (nat_lt.comp pr_number (const 2)) pr_number
    (nat_add.comp (nat_mod.comp (nat_sub.comp pr_number (const 2)) (const 5))
      (const 2))).of_eq ?_
  intro t
  split <;> cases t <;> simp only [tag,number] at * <;> omega

private theorem pr_arg : Primrec arg := by
  refine (nat_div.comp (nat_sub.comp pr_number (const 2)) (const 5)).of_eq ?_
  intro t
  cases t <;> simp only [arg,number] <;> omega

variable {U : Type} [Primcodable U]
private abbrev Input (U : Type) := U × ℕ × Term

private def kids (p : Input U) : List (Input U) :=
  let t := p.2.2
  let ab := (arg t).unpair
  if tag t < 4 then [] else
    [(p.1,p.2.1,read ab.1),(p.1,if tag t = 6 then p.2.1 else p.2.1+1,read ab.2)]

private theorem pr_kids : Primrec (kids (U := U)) := by
  have t : Primrec (fun p : Input U => p.2.2) := snd.comp snd
  have ab := unpair.comp (pr_arg.comp t)
  have k := pr_tag.comp t
  have i : Primrec (fun p : Input U => p.2.1) := fst.comp snd
  exact Primrec.ite (nat_lt.comp k (const 4)) (const [])
    (list_cons.comp (fst.pair (i.pair (pr_read.comp (fst.comp ab))))
      (list_cons.comp (fst.pair ((Primrec.ite (Primrec.eq.comp k (const 6)) i
        (succ.comp i)).pair (pr_read.comp (snd.comp ab)))) (const [])))

private def build (v : Input U → Term) (p : Input U) (l : List Term) : Term :=
  let k := tag p.2.2
  let a := l.getD 0 type
  let b := l.getD 1 type
  if k = 2 then v p else
  if k = 4 then pi a b else
  if k = 5 then lam a b else
  if k = 6 then app a b else p.2.2

private theorem pr_build {v : Input U → Term} (hv : Primrec v) :
    Primrec₂ fun p l => some (build v p l) := by
  have t : Primrec (fun p : Input U × List Term => p.1.2.2) := snd.comp (snd.comp fst)
  have k := pr_tag.comp t
  have a : Primrec (fun p : Input U × List Term => p.2.getD 0 type) :=
    (list_getD type).comp snd (const 0)
  have b : Primrec (fun p : Input U × List Term => p.2.getD 1 type) :=
    (list_getD type).comp snd (const 1)
  exact to₂ (option_some.comp <|
    Primrec.ite (Primrec.eq.comp k (const 2)) (hv.comp fst) <|
    Primrec.ite (Primrec.eq.comp k (const 4)) (pr_pi.comp a b) <|
    Primrec.ite (Primrec.eq.comp k (const 5)) (pr_lam.comp a b) <|
    Primrec.ite (Primrec.eq.comp k (const 6)) (pr_app.comp a b) t)



omit [Primcodable U] in
private theorem smaller (p : Input U) : ∀ q ∈ kids p, q.2.2.number < p.2.2.number := by
  obtain ⟨u,k,t⟩ := p
  cases t <;> simp [kids,tag,arg,read_number]
  all_goals
    rename_i a b
    have := Nat.left_le_pair a.number b.number
    have := Nat.right_le_pair a.number b.number
    simp only [number]; omega

theorem pr_lift : Primrec fun p : Input ℕ => lift p.1 p.2.1 p.2.2 := by
  let v (p : Input ℕ) := var (if arg p.2.2 < p.2.1 then arg p.2.2 else arg p.2.2 + p.1)
  have idx : Primrec (fun p : Input ℕ => arg p.2.2) := pr_arg.comp (snd.comp snd)
  have hv : Primrec v := pr_var.comp (Primrec.ite
    (nat_lt.comp idx (fst.comp snd)) idx (nat_add.comp idx fst))
  apply nat_omega_rec' _ (pr_number.comp (snd.comp snd)) pr_kids (pr_build hv) smaller
  rintro ⟨u,k,t⟩
  cases t <;> simp [build,kids,tag,arg,v,read_number,lift,List.getD]; rfl

theorem pr_plug : Primrec fun p : Input Term => plug p.1 p.2.1 p.2.2 := by
  let v (p : Input Term) :=
    if arg p.2.2 < p.2.1 then var (arg p.2.2) else
    if arg p.2.2 = p.2.1 then lift p.2.1 0 p.1 else var (arg p.2.2 - 1)
  have idx : Primrec (fun p : Input Term => arg p.2.2) := pr_arg.comp (snd.comp snd)
  have k : Primrec (fun p : Input Term => p.2.1) := fst.comp snd
  have hv : Primrec v := Primrec.ite (nat_lt.comp idx k) (pr_var.comp idx)
    (Primrec.ite (Primrec.eq.comp idx k) (pr_lift.comp (k.pair ((const 0).pair fst)))
      (pr_var.comp (nat_sub.comp idx (const 1))))
  apply nat_omega_rec' _ (pr_number.comp (snd.comp snd)) pr_kids (pr_build hv) smaller
  rintro ⟨u,k,t⟩
  cases t <;> simp [build,kids,tag,arg,v,read_number,plug,List.getD]; rfl

end Ipse.Calculus.Term
