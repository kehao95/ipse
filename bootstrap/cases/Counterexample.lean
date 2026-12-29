import Bridge
import History
open Horos.History
example : ¬ (∀ {U V W T S L : Type}
    (machine : System U V W) (tick : V) (view : U → S) (cache : U → T) (label : U → L)
    (_sees : Depends cache view) (_labels : Depends cache label)
    (_stable : machine.Closed label) (old new : U) (_eq : cache old = cache new),
    label old = label new ∧ machine.refineAt view tick old = machine.refineAt view tick new) := by
  intro h
  let m : System ℕ Unit Unit := ⟨fun n _ => n+1, fun _ => ()⟩
  let cache := fun n : ℕ => n == 1
  let label := fun _ : ℕ => ()
  have e := h m () cache cache label (fun _ _ e => e)
    (fun _ _ _ => rfl) ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ 0 2 rfl
  have bad : (true, false).2 = true := congrArg Prod.snd e.2.symm
  contradiction
