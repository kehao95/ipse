import Bridge
import History
open Horos.History
theorem recover_next_view {U V W T S L : Type}
    (machine : System U V W) (tick : V) (view : U → S) (cache : U → T) (label : U → L)
    (sees : Depends cache view) (labels : Depends cache label)
    (stable : machine.Closed cache) (old new : U) (eq : cache old = cache new) :
    machine.refineAt view tick old = machine.refineAt view tick new ∧ label old = label new := by horos_prove
