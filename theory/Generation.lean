import Local
import Frontier

/-! L2 (Reachability): finite-premise closure, finite grounded logs,
closed-set barriers, local gain, and demand-driven mutual induction
(GENERATION §§1–3). Neither materials nor encounter kinds need be enumerable;
only the premises of each concrete step instance are finite. -/
namespace Ipse.Generation

section Closure

structure Step (X K : Type) where
  kind : K
  inputs : List X
  output : X

variable {X K : Type}
abbrev Law (X K : Type) := Set (Step X K)

def Enabled (e : Step X K) (D : Set X) : Prop := ∀ x ∈ e.inputs, x ∈ D

def Closed (R : Law X K) (D : Set X) : Prop :=
  ∀ e ∈ R, Enabled e D → e.output ∈ D

def layer (R : Law X K) (S : Set X) : ℕ → Set X
  | 0 => S
  | n+1 => layer R S n ∪ {x | ∃ e ∈ R, Enabled e (layer R S n) ∧ e.output = x}

def closure (R : Law X K) (S : Set X) : Set X := {x | ∃ n, x ∈ layer R S n}

variable {R L : Law X K} {S D Q : Set X} {x : X}

theorem seed : S ⊆ closure R S := fun _ h => ⟨0,h⟩

theorem growing (R : Law X K) (S : Set X) : Monotone (layer R S) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

private theorem together (xs : List X) (h : ∀ x ∈ xs, x ∈ closure R S) :
    ∃ n, ∀ x ∈ xs, x ∈ layer R S n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := h a (by simp)
    obtain ⟨m, hm⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨max n m, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hl
    · exact growing R S (le_max_left _ _) hn
    · exact growing R S (le_max_right _ _) (hm x hl)

theorem closed (R : Law X K) (S : Set X) : Closed R (closure R S) := by
  intro e hr h
  obtain ⟨n, hn⟩ := together e.inputs h
  exact ⟨n+1, Or.inr ⟨e,hr,hn,rfl⟩⟩

theorem least (s : S ⊆ D) (d : Closed R D) : closure R S ⊆ D := by
  rintro x ⟨n,h⟩
  induction n generalizing x with
  | zero => exact s h
  | succ n ih =>
    rcases h with h | ⟨e,he,ok,rfl⟩
    · exact ih h
    · exact d e he (fun a ha => ih (ok a ha))

theorem mono (sub : R ⊆ L) (s : S ⊆ D) : closure R S ⊆ closure L D :=
  least (s.trans seed) (fun e he => closed L D e (sub he))

theorem reuse (h : x ∈ closure R S) : closure R (insert x S) = closure R S :=
  Set.Subset.antisymm (least (Set.insert_subset h seed) (closed R S))
    (mono (Set.Subset.refl R) (Set.subset_insert x S))

/-- Newest step first. The list records actual instances, including
ordered, repeated uses. Its tail is exactly the earlier work. -/
def stock (S : Set X) (l : List (Step X K)) : Set X :=
  S ∪ {x | ∃ e ∈ l, e.output = x}

inductive Log (R : Law X K) (S : Set X) : List (Step X K) → Prop where
  | nil : Log R S []
  | add {l e} : Log R S l → e ∈ R → Enabled e (stock S l) → Log R S (e :: l)

variable {l r : List (Step X K)}

private theorem growStock (sub : l ⊆ r) : stock S l ⊆ stock S r := by
  rintro _ (h | ⟨e,he,rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨e,sub he,rfl⟩

theorem Log.append (a : Log R S l) (b : Log R S r) : Log R S (l ++ r) := by
  induction a with
  | nil => exact b
  | add _ he ok ih =>
    exact .add ih he fun _ h => growStock (List.subset_append_left _ _) (ok _ h)

theorem Log.replay (h : Log R S l)
    (sim : ∀ e ∈ l, e.output ∈ closure L {a | a ∈ e.inputs}) :
    stock S l ⊆ closure L S := by
  induction h with
  | nil =>
    rintro x (hs | ⟨e,he,_⟩)
    · exact seed hs
    · contradiction
  | @add l e _ _ ok ih =>
    have prior := ih (fun f hf => sim f (List.mem_cons_of_mem _ hf))
    rintro x (hs | ⟨f,hf,rfl⟩)
    · exact seed hs
    rcases List.mem_cons.mp hf with rfl | hl
    · exact least (fun a ha => prior (ok a ha)) (closed L S) (sim _ (by simp))
    · exact prior (Or.inr ⟨f,hl,rfl⟩)

theorem Log.valid (h : Log R S l) : ∀ e ∈ l, e ∈ R := by
  induction h with
  | nil => simp
  | add _ he _ ih => exact List.forall_mem_cons.mpr ⟨he,ih⟩

theorem Log.sound (h : Log R S l) : stock S l ⊆ closure R S :=
  h.replay fun e he => closed R _ e (h.valid e he) (fun _ ha => seed ha)

theorem log_iff : x ∈ closure R S ↔ ∃ l, Log R S l ∧ x ∈ stock S l := by
  refine ⟨?_, fun ⟨_,h,hx⟩ => h.sound hx⟩
  suffices cover : closure R S ⊆ {a | ∃ l, Log R S l ∧ a ∈ stock S l} from fun h => cover h
  refine least ?_ ?_
  · exact fun _ s => ⟨[],.nil,Or.inl s⟩
  intro e he use
  have pack (xs : List X) (sub : xs ⊆ e.inputs) :
      ∃ l, Log R S l ∧ ∀ a ∈ xs, a ∈ stock S l := by
    induction xs with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons a xs ih =>
      obtain ⟨l,hl,ha⟩ := use a (sub (by simp))
      obtain ⟨r,hr,ok⟩ := ih fun _ h => sub (List.mem_cons_of_mem _ h)
      refine ⟨_,hl.append hr,fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | h
      · exact growStock (List.subset_append_left _ _) ha
      · exact growStock (List.subset_append_right _ _) (ok b h)
  obtain ⟨l,hl,ok⟩ := pack e.inputs (List.Subset.refl _)
  exact ⟨_,.add hl he ok,Or.inr ⟨e,by simp,rfl⟩⟩

def Reaches (R : Law X K) (S Q : Set X) : Prop := ∃ x ∈ Q, x ∈ closure R S

def Escapes (R : Law X K) (D : Set X) : Prop :=
  ∃ e ∈ R, Enabled e D ∧ e.output ∉ D

theorem finite_iff : Reaches R S Q ↔ ∃ l, Log R S l ∧ ∃ x ∈ Q, x ∈ stock S l := by
  constructor
  · rintro ⟨x,hq,h⟩
    obtain ⟨l,ok,hx⟩ := log_iff.mp h
    exact ⟨l,ok,x,hq,hx⟩
  · rintro ⟨l,ok,x,hq,hx⟩
    exact ⟨x,hq,ok.sound hx⟩

theorem cut_iff : Reaches R S Q ↔ ∀ D, S ⊆ D → Disjoint D Q → Escapes R D := by
  constructor
  · rintro ⟨x,hq,hx⟩ D sub sep
    by_contra h
    have c : Closed R D := fun e he ok =>
      by_contra fun ne => h ⟨e,he,ok,ne⟩
    exact Set.disjoint_left.mp sep (least sub c hx) hq
  · intro cross
    by_contra never
    have d : Disjoint (closure R S) Q :=
      Set.disjoint_left.mpr fun x hx hq => never ⟨x,hq,hx⟩
    obtain ⟨e,he,ok,out⟩ := cross _ seed d
    exact out (closed R S e he ok)

/-- Specialization to the existing binary laws, with the same input identities. -/
def binary (B : Local.Law X) : Law X Unit :=
  {e | ∃ a b, e.inputs = [a,b] ∧ B a b e.output}

theorem binary_iff (B : Local.Law X) : x ∈ closure (binary B) S ↔ Local.Can B (· ∈ S) x := by
  constructor
  · intro hx
    refine least (D := {z | Local.Can B (· ∈ S) z}) (fun _ s => ⟨0,.input s⟩) ?_ hx
    rintro e ⟨a,b,eq,h⟩ ok
    exact Local.Can.meet h (ok a (by simp [eq])) (ok b (by simp [eq]))
  · rintro ⟨d,h⟩
    induction h with
    | input s => exact seed s
    | @meet a b c n step _ _ left right =>
      apply closed (binary B) S ⟨(),[a,b],c⟩ ⟨a,b,rfl,step⟩
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact left
      · exact right
end Closure

section LocalGain

variable {X K : Type} {R U : Law X K} {S Q : Set X}

def extend (R U : Law X K) (A : Set K) : Law X K :=
  R ∪ {e | e ∈ U ∧ e.kind ∈ A}

private theorem Log.restrict {l : List (Step X K)} (run : Log R S l)
    {L : Law X K} (keep : ∀ e ∈ l, e ∈ L) : Log L S l := by
  induction run with
  | nil => exact .nil
  | add _ _ ok ih =>
    exact .add (ih fun a ha => keep a (by simp [ha])) (keep _ (by simp)) ok

/-- A finite set of new kinds suffices even if infinitely many were offered. -/
theorem finite_support (h : Reaches (R ∪ U) S Q) :
    ∃ F : Finset K, Reaches (extend R U F) S Q := by
  classical
  obtain ⟨l,run,last⟩ := finite_iff.mp h
  refine ⟨(l.map Step.kind).toFinset, finite_iff.mpr ⟨l,run.restrict ?_,last⟩⟩
  intro e he
  rcases run.valid e he with he' | he'
  · exact Or.inl he'
  · exact Or.inr ⟨he',List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)⟩

/-- In one minimal cooperation, restoring each kind crosses the barrier left
by all the others. No claim of uniqueness or a decision procedure. -/
theorem local_gain (old : ¬ Reaches R S Q) (new : Reaches (R ∪ U) S Q) :
    ∃ F : Finset K, F.Nonempty ∧ Reaches (extend R U F) S Q ∧
      (∀ G : Finset K, G ⊂ F → ¬ Reaches (extend R U G) S Q) ∧
      ∀ k ∈ F, ∃ D : Set X, S ⊆ D ∧ Disjoint D Q ∧
        Closed (extend R U ((F : Set K) \ {k})) D ∧
        ∃ e ∈ U, e.kind = k ∧ Enabled e D ∧ e.output ∉ D := by
  classical
  obtain ⟨A,ha⟩ := finite_support new
  obtain ⟨F,_,hf,minF⟩ := minimal_below
    (P := fun f : Finset K => Reaches (extend R U f) S Q) ha
  refine ⟨F,?_,hf,minF,?_⟩
  · by_contra empty
    have eq : extend R U F = R := by
      ext e
      exact ⟨fun h => h.elim id (fun u => False.elim (empty ⟨_,u.2⟩)), Or.inl⟩
    exact old (eq ▸ hf)
  intro k hk
  let L := extend R U ((F : Set K) \ {k})
  have no : ¬ Reaches L S Q := by
    simpa only [Finset.coe_erase, L] using minF (F.erase k) (Finset.erase_ssubset hk)
  let D := closure L S
  have sep : Disjoint D Q := Set.disjoint_left.mpr fun x hx q => no ⟨x,q,hx⟩
  obtain ⟨e,use,ok,out⟩ := cut_iff.mp hf D seed sep
  have absent : e ∉ L := fun he => out (closed L S e he ok)
  rcases use with r | ⟨u,mem⟩
  · exact (absent (Or.inl r)).elim
  have key : e.kind = k := by_contra fun ne => absent (Or.inr ⟨u,mem,ne⟩)
  exact ⟨D,seed,sep,closed L S,e,u,key,ok,out⟩

end LocalGain

section MutualInduction

/-- Shared induction: a set of parameters is sufficient once every use on
the immediate predecessor stays inside it. The set may be infinite. -/
theorem simultaneous {I : Type} (D : ℕ → I → Prop) (P : Set I) (needs : I → Set I)
    (base : ∀ i ∈ P, D 0 i)
    (use : ∀ n i, i ∈ P → (∀ j ∈ needs i, D n j) → D (n+1) i)
    (safe : ∀ i ∈ P, needs i ⊆ P) : ∀ n i, i ∈ P → D n i := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih => exact fun i hi => use n i hi (fun j hj => ih j (safe i hi hj))

/-- Compute the induction domain from the requested parameters and
the predecessor dependencies, without taking an invariant as input. -/
def demands {I : Type} (needs : I → Set I) : Law I Unit :=
  {e | ∃ i, e.inputs = [i] ∧ e.output ∈ needs i}

theorem from_demands {I : Type} (D : ℕ → I → Prop) (P : Set I) (needs : I → Set I)
    (base : ∀ i ∈ closure (demands needs) P, D 0 i)
    (use : ∀ n i, i ∈ closure (demands needs) P →
      (∀ j ∈ needs i, D n j) → D (n+1) i) : ∀ n i, i ∈ P → D n i := by
  have safe : ∀ i ∈ closure (demands needs) P, needs i ⊆ closure (demands needs) P := by
    intro i hi j hj
    apply closed (demands needs) P ⟨(),[i],j⟩ ⟨i,rfl,hj⟩
    intro x hx
    have : x = i := List.mem_singleton.mp hx
    exact this ▸ hi
  exact fun n i hi => simultaneous D _ needs base use safe n i (seed hi)

theorem coupled (A B : ℕ → Prop) (a : A 0) (b : B 0)
    (left : ∀ n, B n → A (n+1)) (right : ∀ n, A n → B (n+1)) :
    ∀ n, A n ∧ B n := by
  let D (n : ℕ) (i : Bool) := if i then A n else B n
  have both := from_demands D Set.univ (fun i => {!i}) (by
    rintro (_|_) _
    · exact b
    · exact a) (by
    rintro n (_|_) _ prev
    · exact right n (prev true rfl)
    · exact left n (prev false rfl))
  exact fun n => ⟨both n true trivial,both n false trivial⟩

/-- Both directions alone do not make same-size circular support sound. -/
theorem circular : ¬ (∀ A B : Prop, (A → B) → (B → A) → A ∧ B) :=
  fun h => (h False False id id).1

theorem missing_base :
    ∃ A B : ℕ → Prop, A 0 ∧ (∀ n, B n → A (n+1)) ∧
      (∀ n, A n → B (n+1)) ∧ ¬ A 1 :=
  ⟨fun n => n ≠ 1, fun n => n ≠ 0, by decide,
    fun _ h e => h (Nat.succ.inj e), fun _ _ => Nat.succ_ne_zero _, not_not.mpr rfl⟩

end MutualInduction
end Ipse.Generation
