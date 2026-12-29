import Conditional
import Instruction

/-! Actual L1 rule proposals. A draft contains only finite syntax.
    The syntactic proposals are independent of the target and proof.
    No syntax code can introduce a new assumption outside the authorised book. -/
namespace Ipse.Universal.LF
open Generation Calculus Calculus.Term Calculus.Judgment ProofSpace
open Cell Ipse.L2

/-- A finite assignment and a position in the schema list encode one draft.
    No call to the rule checker is needed to decode these coordinates. -/
abbrev Params := Sig × Ctx × Term × Term × Term × Term × ℕ × Decl

def templates (p : Params) : List Instruction :=
  let (s,g,a,b,t,u,i,d) := p
  [.declare s a b, .define s a t b, .root s, .bind s g a,
   .refl s a, .sym s a b, .trans s a b t, .beta s a t u, .delta s i a t,
   .underPi s a b t u, .underLam s a b t u, .underApp s a b t u,
   .universeRule s g, .variableRule s g i a, .constantRule s g i d,
   .form s g a b t, .intro s g a b t u, .elim s g a b t u,
   .convert s g t a b u, .submit s g a b]

private def fields (s : Sig) (g : Ctx := []) (a b t u : Term := type)
    (i : ℕ := 0) (d : Decl := ⟨type,none⟩) : Params := (s,g,a,b,t,u,i,d)

def assignment : Instruction → Params
  | .declare s a b => fields s [] a b
  | .define s a t b => fields s [] a b t
  | .root s => fields s
  | .bind s g a => fields s g a
  | .refl s a => fields s [] a
  | .sym s a b => fields s [] a b
  | .trans s a b t => fields s [] a b t
  | .beta s a t u => fields s [] a type t u
  | .delta s i a t => fields s [] a type t type i
  | .underPi s a b t u | .underLam s a b t u | .underApp s a b t u => fields s [] a b t u
  | .universeRule s g => fields s g
  | .variableRule s g i a => fields s g a (i := i)
  | .constantRule s g i d => fields s g (i := i) (d := d)
  | .form s g a b t => fields s g a b t
  | .intro s g a b t u | .elim s g a b t u => fields s g a b t u
  | .convert s g t a b u => fields s g a b t u
  | .submit s g a b => fields s g a b

theorem covers (d : Instruction) : d ∈ templates (assignment d) := by
  cases d <;> simp [templates,assignment,fields]

instance : Encodable Instruction := Encodable.ofLeftInjection
  (fun d => (assignment d,(templates (assignment d)).idxOf d))
  (fun p => (templates p.1)[p.2]?)
  (fun d => List.getElem?_idxOf (covers d))

abbrev Instance := Step Judgment Unit
def emit (xs : List Judgment) (q : Judgment) : Option Instance := some ⟨(),xs,q⟩
def raw (d : Instruction) : Option Instance := (L2.emit d).map Subtype.val

theorem raw_iff (e : Instance) : (∃ d, raw d = some e) ↔ Rule e.inputs e.output := by
  refine ⟨?_,every_instance e⟩
  rintro ⟨d,h⟩
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact a.property

/-- One and the same finite index interpretation for every signature.
    Slot zero offers only the empty signature. -/
def offers : Offers Sig Judgment
  | _, 0 => emit [] (valid [])
  | s, i+1 => do
    let d : Instruction ← Encodable.decode i
    let e ← raw d
    if e.output.signature <+: s then some e else none

theorem book (s : Sig) (e : Instance) :
    e ∈ rules offers s ↔ e = ⟨(),[],valid []⟩ ∨ e ∈ law s := by
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | zero => exact Or.inl (Option.some.inj hi.symm)
    | succ i =>
      simp only [offers,Option.bind_eq_bind,Option.bind_eq_some_iff] at hi
      obtain ⟨d,_,e',rawEq,auth⟩ := hi
      split at auth
      · cases auth
        exact Or.inr ⟨by assumption,(raw_iff _).mp ⟨d,rawEq⟩⟩
      · contradiction
  · rintro (rfl | ⟨hp,rule⟩)
    · exact ⟨0,rfl⟩
    obtain ⟨d,hd⟩ := (raw_iff _).mpr rule
    exact ⟨Encodable.encode d + 1,by simp [offers,Encodable.encodek,hd,hp]⟩

theorem restore (s : Sig) : closure (rules offers s) ∅ = Space s := by
  apply Set.Subset.antisymm
  · refine least (Set.empty_subset _) ?_
    intro e he ready
    rcases (book s e).mp he with rfl | legal
    · exact seed rfl
    · exact closed _ _ e legal ready
  · refine least ?_ ?_
    · rintro _ (rfl : _ = valid [])
      exact closed _ _ ⟨(),[],valid []⟩ ((book _ _).mpr (Or.inl rfl)) (by simp [Enabled])
    · exact fun e he ready => closed _ _ e ((book _ _).mpr (Or.inr he)) ready

theorem all_judgments (B : Set Sig) (s : Sig) (q : Judgment) :
    (∃ n, clause s [] q ∈ Universal.stage offers B n) ↔
      s ∈ B ∧ q.signature <+: s ∧ Derives q := by
  rw [exact_space,restore,space_iff]

theorem together (B : Set Sig) (s : Sig) (g : Ctx) (p j : Term) :
    (∃ n, clause s [] (answer s g p j) ∈ Universal.stage offers B n) ↔
      s ∈ B ∧ Derives (answer s g p j) := by
  rw [all_judgments,and_iff_right (show (answer s g p j).signature <+: s from
    List.prefix_refl _)]

theorem one_seed (s : Sig) (g : Ctx) (j : Term) :
    Provable s g j ↔
    ∃ n p, clause s [] (answer s g p j) ∈ Universal.stage offers {s} n := by
  rw [exists_comm]
  exact exists_congr fun p => ((together {s} s g p j).trans (and_iff_right rfl)).symm

/-- With arbitrary new conditional judgments available to be used as
    intermediate results, every unconditional answer remains exactly L1. -/
theorem with_lemmas (B : Set Sig) (s : Sig) (g : Ctx) (p j : Term) :
    (∃ n, clause s [] ([], Judgment.answer s g p j) ∈
      Universal.stage (Conditional.extend offers) B n) ↔
      s ∈ B ∧ Derives (.answer s g p j) :=
  Conditional.conservative B |>.trans (together B s g p j)

end Ipse.Universal.LF
