import Bridge
import Network
open Horos
theorem admit_request {J U : Type} (book : Rules J U) (small large : Finset U)
    (request : J) (fee : ℕ)
    (available : small ⊆ large) (ok : book.leaf request small fee) :
    ∃ k, book.Tree large request k ∧ k = fee := by horos_prove
