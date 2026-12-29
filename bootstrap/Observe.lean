/-! Inserted by observe.sh in Horos.Series.Bits, immediately after separates.
Rows from the external search are data. Only Bool/list/pair literals reach the
kernel. Failure to find another collision supplies no proof of uniqueness. -/
private abbrev Row := Bool × List Bool × List Bool

private def readWord (word : String) : Option (List Bool) :=
  if word == "_" then some []
  else if word.isEmpty then none
  else word.toList.mapM fun c => match c with
    | '0' => some false
    | '1' => some true
    | _ => none

private def readRow (line : String) : Option Row := do
  let [letter, l, r] := line.splitOn " " | none
  let [a] ← readWord letter | none
  return (a, ← readWord l, ← readWord r)

elab "traceRows " file:str : term => do
  let [left, right, ""] := (← IO.FS.readFile file.getString).splitOn "\n" | throwError "invalid trace length"
  let some x := readRow left | throwError "invalid first row"
  let some y := readRow right | throwError "invalid second row"
  return Lean.toExpr (x, y)

private def found : Row × Row := traceRows "probe/010"
private def contrast : Row × Row := traceRows "probe/011"

/-- A finite witness plus an all-histories argument for the other bit. -/
private theorem characterize {Y : Type} (π : List Bool → Y)
    (r : Row) (yes : π r.2.1 = π r.2.2 ∧
      π (r.2.1 ++ [r.1]) ≠ π (r.2.2 ++ [r.1]))
    (no : ∀ i j, π i = π j → π (i ++ [!r.1]) = π (j ++ [!r.1])) (a : Bool) :
    separates π a ↔ a = r.1 := by
  constructor
  · rintro ⟨i, j, eq, diff⟩
    by_contra bad
    rw [Bool.eq_not_of_ne bad] at diff
    exact diff (Prod.ext eq (no _ _ eq))
  · rintro rfl
    exact ⟨_, _, yes.1, fun e => yes.2 (congrArg Prod.snd e)⟩

/-- Derive the last-letter recurrence for any nonempty pattern. -/
private theorem expose (p : Bool) (ps u : List Bool) (a : Bool) :
    N (p :: ps) (u ++ [a]) = N (p :: ps) u +
      if (p :: ps).getLast (by simp) = a then N (p :: ps).dropLast u else 0 := by
  have h := N_snoc (p :: ps).dropLast u ((p::ps).getLast (by simp)) a
  rw [List.dropLast_concat_getLast] at h
  exact h

private def Chain (f : List Bool → ℚ) (cert : Row × Row) : Prop :=
  (∀ a, separates f a ↔ a = cert.1.1) ∧
  (∀ a, separates ((stream f).refineAt f cert.1.1) a ↔ a = cert.2.1)

-- In each step the observation is selected by the certificate.
-- Check the actual pair by reduction, then normalize arbitrary next readings.
macro "check_chain " f:ident " with " cert:ident : tactic =>
  `(tactic| (
    constructor
    · intro a
      refine characterize $f ($cert).1 (by decide +kernel) ?_ a
      intro u v eq
      unfold $f $cert at *
      simp only [expose] at eq ⊢
      simp [eq]
    · intro a
      refine characterize ((stream $f).refineAt $f ($cert).1.1) ($cert).2 (by decide +kernel) ?_ a
      intro u v eq
      unfold $f $cert at *
      simp only [History.System.refineAt, stream, expose, Prod.mk.injEq] at eq ⊢
      simp [expose] at eq ⊢
      constructor <;> linarith))

private theorem primary : Chain F found := by check_chain F with found
private theorem swapped : Chain G contrast := by check_chain G with contrast
