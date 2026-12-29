import Bridge
theorem missing (A B : Nat → Prop) (a : A 0)
    (f : ∀ k, B k → A (k+1)) (g : ∀ k, A k → B (k+1)) :
    ∀ n, A n := by ipse_prove

theorem loop (P Q : Nat → Prop) (p : P 0) (q : Q 0)
    (f : ∀ k, Q k → P k) (g : ∀ k, P k → Q k) :
    ∀ n, P n := by ipse_prove
