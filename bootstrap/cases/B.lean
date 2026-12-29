import Bridge
import Residual
open Ipse.Residual
theorem compare_costs {S A : Type} (pay floor : S → A → ℝ) (opt capped : S → ℝ)
    (i j : S) (available : Upper pay floor capped) (best : Least pay floor opt) :
    opt j ≤ capped j ∧ opt i ≤ capped i := by ipse_prove
