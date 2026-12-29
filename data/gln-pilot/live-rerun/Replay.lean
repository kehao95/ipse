import MultisetPairs
open Multiset SectionsAndComplements.Close.Gu.Order
theorem pairs_cons_nonzero {α : Type} (a : α) (A B : Multiset α) :
    pairs (a ::ₘ A) (a ::ₘ B) ≠ 0 :=
  (fun (h0 : (pairs (a ::ₘ A) (a ::ₘ B) = 0)) => ((((fun hd ha hb => Multiset.disjoint_left.mp hd ha hb) (pairs_eq_zero.mp h0)) (Multiset.mem_cons_self a A)) (Multiset.mem_cons_self a B)))
#print axioms pairs_cons_nonzero
