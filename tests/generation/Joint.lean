import Bridge
-- Neither conclusion is a simultaneous induction hypothesis.
theorem pairSteps (A B : Nat → Prop) (a : A 0) (b : B 0)
    (f : ∀ k, B k → A (k+1)) (g : ∀ k, A k → B (k+1)) :
    (∀ n, A n) ∧ (∀ n, B n) := by ipse_prove

-- Only exports from below the previous root are visible in this control.
theorem renamed (U V : Nat → Prop) (v : V 0) (u : U 0)
    (left : ∀ j, U j → V (Nat.succ j)) (right : ∀ j, V j → U (Nat.succ j))
    (n : Nat) : V n := by ipse_prove

theorem more (A B C : Nat → Prop) (a : A 0) (b : B 0) (c : C 0)
    (f : ∀ k, B k → C k → A (k+1)) (g : ∀ k, C k → B (k+1))
    (h : ∀ k, A k → C (k+1)) : ∀ n, A n := by ipse_prove

#print axioms pairSteps
#print axioms renamed
#print axioms more
