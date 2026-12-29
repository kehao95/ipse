import Discovery
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
Local computation in an open theory network. A packet may itself be a checked
conditional construction. The type of possible packets need not be finite.
All statements concern one scope with persistent access to published inputs.
Depth counts successive binary interactions, not work, storage or latency.
-/

namespace Ipse.Local
universe u v
variable {E : Type u} {V : Type v}

abbrev Law (E : Type u) := E → E → E → Prop

/-- A finite explanation, preserving the exact output, of height at most d. -/
inductive Depth (R : Law E) (S : E → Prop) : ℕ → E → Prop where
  | input {x d} : S x → Depth R S d x
  | meet {x y z d} : R x y z → Depth R S d x → Depth R S d y → Depth R S (d+1) z

def Can (R : Law E) (S : E → Prop) (z : E) := ∃ d, Depth R S d z
def pair (x y : E) (a : E) := a = x ∨ a = y

variable {R L : Law E} {S T : E → Prop} {x y z : E} {n m k : ℕ}

theorem Depth.more (h : Depth R S n x) (le : n ≤ m) : Depth R S m x := by
  induction h generalizing m with
  | input s => exact .input s
  | meet e _ _ a b =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ m => exact .meet e (a (Nat.le_of_succ_le_succ le)) (b (Nat.le_of_succ_le_succ le))

theorem Can.meet (e : R x y z) (a : Can R S x) (b : Can R S y) : Can R S z := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  exact ⟨max i j + 1, .meet e (hi.more (le_max_left i j)) (hj.more (le_max_right i j))⟩

/-- A cached derivation can be inlined with an additive depth allowance. -/
theorem Depth.subst (h : Depth R S n x) (f : ∀ a, S a → Depth R T m a) :
    Depth R T (m+n) x := by
  induction h with
  | @input a d s => exact (f a s).more (Nat.le_add_right _ _)
  | meet e _ _ a b => exact .meet e a b

theorem Can.subst (h : Can R S x) (f : ∀ a, S a → Can R T a) : Can R T x := by
  obtain ⟨_, p⟩ := h
  induction p with
  | input s => exact f _ s
  | meet e _ _ a b => exact Can.meet e a b

/-- A local test for simulating an entire open system. One may replace a
missing direct meeting by any derivation from exactly those two inputs. -/
theorem simulation_iff :
    (∀ S z, Can R S z → Can L S z) ↔
    (∀ x y z, R x y z → Can L (pair x y) z) := by
  constructor
  · exact fun all x y z e => all _ z
      ⟨1, .meet e (.input (Or.inl rfl)) (.input (Or.inr rfl))⟩
  · rintro localStep S z ⟨_, p⟩
    induction p with
    | input s => exact ⟨0, .input s⟩
    | meet e _ _ a b =>
      apply (localStep _ _ _ e).subst
      rintro _ (rfl | rfl)
      · exact a
      · exact b

/-- Exact criterion for a uniform multiplicative bound on causal depth. -/
theorem stretch_iff :
    (∀ S d z, Depth R S d z → Depth L S (k*d) z) ↔
    (∀ x y z, R x y z → Depth L (pair x y) k z) := by
  constructor
  · intro all x y z e
    simpa only [Nat.mul_one] using all (pair x y) 1 z
      (.meet e (.input (Or.inl rfl)) (.input (Or.inr rfl)))
  · intro localStep S d z p
    induction p with
    | input s => exact .input s
    | meet e _ _ a b =>
      rw [Nat.mul_succ]
      apply (localStep _ _ _ e).subst
      rintro _ (rfl | rfl)
      · exact a
      · exact b

/-! A worker only sees packets delivered to its own address. Time numbers
order events for the proof. Workers need no shared barrier or global clock. -/

def routed (R : Law E) (atSite : E → V → Prop) : Law E :=
  fun a b c => R a b c ∧ ∃ i, atSite a i ∧ atSite b i

/-- A record of publication and local receipt. An earlier receipt can be
read back. Receipt time may differ across workers. -/
structure Trace (R : Law E) (S : E → Prop) (atSite : E → V → Prop) where
  pub : ℕ → E → Prop
  got : ℕ → V → E → Prop
  source : ∀ t i a, got t i a → atSite a i ∧ ∃ u ≤ t, pub u a
  cause : ∀ t c, pub t c → S c ∨ ∃ i a b u v, u < t ∧ v < t ∧ got u i a ∧ got v i b ∧ R a b c

variable {addr : E → V → Prop}

namespace Trace
variable (w : Trace R S addr)

/-- No fairness required. Even a stopped run cannot justify a cycle by itself. -/
theorem sound (t : ℕ) (c : E) (p : w.pub t c) : Depth (routed R addr) S t c := by
  induction t using Nat.strong_induction_on generalizing c with
  | ind t ih =>
    rcases w.cause t c p with seed | ⟨i,a,b,u,v,hu,hv,ha,hb,e⟩
    · exact .input seed
    obtain ⟨sa,s,hs,pa⟩ := w.source _ _ _ ha
    obtain ⟨sb,r,hr,pb⟩ := w.source _ _ _ hb
    have ls := Nat.lt_of_le_of_lt hs hu
    have lr := Nat.lt_of_le_of_lt hr hv
    have left := ih s ls _ pa
    have right := ih r lr _ pb
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ ls)
    | succ t =>
      exact .meet ⟨e,i,sa,sb⟩ (left.more (Nat.le_of_lt_succ ls))
        (right.more (Nat.le_of_lt_succ lr))

/-- Explicit finite logs bounding all publication and delivery events.
Only a finite cover is required. Logs may include repeated events. -/
def FiniteLog : Prop :=
  (∃ pubs : List (ℕ × E), ∀ t x, w.pub t x → (t,x) ∈ pubs) ∧
  (∃ inbox : List (ℕ × V × E), ∀ t i x, w.got t i x → (t,i,x) ∈ inbox)

/-- Merge two finite causal traces, delivering only the two selected
outputs to the worker at their common endpoint. -/
private theorem merge {a b c : E} {d : ℕ}
    (l r : Trace R S addr) (fl : l.FiniteLog) (fr : r.FiniteLog)
    (hl : l.pub d a) (hr : r.pub d b) (e : routed R addr a b c) :
    ∃ w : Trace R S addr, w.FiniteLog ∧ w.pub (d+1) c := by
  obtain ⟨rule,i,ha,hb⟩ := e
  let send := fun (t : ℕ) (x : E) => l.pub t x ∨ r.pub t x ∨ (t = d+1 ∧ x = c)
  let recv := fun (t : ℕ) (k : V) (x : E) =>
    l.got t k x ∨ r.got t k x ∨ (t = d ∧ k = i ∧ (x = a ∨ x = b))
  have source : ∀ t k x, recv t k x → addr x k ∧ ∃ s ≤ t, send s x := by
    rintro t k x (u | v | ⟨rfl,rfl,hx⟩)
    · obtain ⟨hk,s,hs,ps⟩ := l.source _ _ _ u
      exact ⟨hk,s,hs,Or.inl ps⟩
    · obtain ⟨hk,s,hs,ps⟩ := r.source _ _ _ v
      exact ⟨hk,s,hs,Or.inr (Or.inl ps)⟩
    · rcases hx with rfl|rfl
      · exact ⟨ha,_,le_rfl,Or.inl hl⟩
      · exact ⟨hb,_,le_rfl,Or.inr (Or.inl hr)⟩
  have cause : ∀ t x, send t x → S x ∨ ∃ k p q s u, s < t ∧ u < t ∧
      recv s k p ∧ recv u k q ∧ R p q x := by
    rintro t x (ll | rr | ⟨rfl,rfl⟩)
    · rcases l.cause _ _ ll with h | ⟨k,p,q,s,u,hs,hu,hp,hq,j⟩
      · exact Or.inl h
      · exact Or.inr ⟨k,p,q,s,u,hs,hu,Or.inl hp,Or.inl hq,j⟩
    · rcases r.cause _ _ rr with h | ⟨k,p,q,s,u,hs,hu,hp,hq,j⟩
      · exact Or.inl h
      · exact Or.inr ⟨k,p,q,s,u,hs,hu,Or.inr (Or.inl hp),Or.inr (Or.inl hq),j⟩
    · exact Or.inr ⟨i,a,b,d,d,Nat.lt_succ_self d,Nat.lt_succ_self d,
        Or.inr (Or.inr ⟨rfl,rfl,Or.inl rfl⟩),Or.inr (Or.inr ⟨rfl,rfl,Or.inr rfl⟩),rule⟩
  refine ⟨⟨send,recv,source,cause⟩,?_,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨⟨pl,pl'⟩,⟨gl,gl'⟩⟩ := fl
  obtain ⟨⟨pr,pr'⟩,⟨gr,gr'⟩⟩ := fr
  constructor
  · refine ⟨(d+1,c) :: (pl ++ pr), ?_⟩
    rintro t x (ll | rr | ⟨rfl,rfl⟩)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (pl' _ _ ll))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (pr' _ _ rr))
    · exact List.mem_cons_self
  · refine ⟨(d,i,a) :: (d,i,b) :: (gl ++ gr), ?_⟩
    rintro t k x (ll | rr | ⟨rfl,rfl,hx⟩)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (gl' _ _ _ ll)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (gr' _ _ _ rr)))
    · rcases hx with rfl|rfl <;> simp

/-- A single result needs only a finite log, even when there is no fair
enumeration of all possible constructions. This is an existence statement. -/
theorem finite_iff :
    Depth (routed R addr) S n z ↔
      ∃ w : Trace R S addr, w.FiniteLog ∧ w.pub n z := by
  constructor
  · intro h
    induction h with
    | @input x d hx =>
      refine ⟨⟨fun t a => t = d ∧ a = x, fun _ _ _ => False, ?_, ?_⟩, ?_, rfl, rfl⟩
      · exact fun _ _ _ h => False.elim h
      · rintro _ _ ⟨rfl,rfl⟩
        exact Or.inl hx
      · refine ⟨⟨[(d,x)],?_⟩,⟨[],fun _ _ _ h => False.elim h⟩⟩
        rintro _ _ ⟨rfl,rfl⟩
        exact List.mem_cons_self
    | meet e _ _ left right =>
      obtain ⟨l,fl,hl⟩ := left
      obtain ⟨r,fr,hr⟩ := right
      exact merge l r fl fr hl hr e
  · rintro ⟨t,_,p⟩
    exact t.sound _ _ p

/-- These are explicit liveness hypotheses, including late matching. -/
structure Fair : Prop where
  start : ∀ a, S a → ∃ t, w.pub t a
  send : ∀ t a i, w.pub t a → addr a i → ∃ u, w.got u i a
  fire : ∀ u v i a b c, w.got u i a → w.got v i b → R a b c → ∃ t, w.pub t c

theorem eventual (fair : w.Fair) (c : E) :
    (∃ t, w.pub t c) ↔ Can (routed R addr) S c := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,w.sound t c h⟩
  · rintro ⟨_,p⟩
    induction p with
    | input s => exact fair.start _ s
    | meet e _ _ a b =>
      obtain ⟨r,i,f,g⟩ := e
      obtain ⟨t,h⟩ := a
      obtain ⟨u,k⟩ := b
      obtain ⟨_,l⟩ := fair.send _ _ _ h f
      obtain ⟨_,m⟩ := fair.send _ _ _ k g
      exact fair.fire _ _ _ _ _ _ l m r

end Trace

/-- A new checked construction may be priceless in a short search without
changing the unbounded closure. The old derivation need be paid only once
along each causal path in this depth account. -/
theorem reuse (prior : Depth R S m x) (next : Depth R (fun a => S a ∨ a = x) n z) :
    Depth R S (m+n) z := by
  apply next.subst
  rintro _ (old | rfl)
  · exact .input old
  · exact prior

/-- Without a common worker the pair may still meet indirectly. This condition
is sufficient for every fair run; `simulation_iff` also gives its necessity
for reachability on all inputs, independently of scheduling. -/
theorem Trace.complete (w : Trace R S addr) (fair : w.Fair)
    (cover : ∀ a b c, R a b c → Can (routed R addr) (pair a b) c) (c : E) :
    (∃ t, w.pub t c) ↔ Can R S c := by
  rw [w.eventual fair c]
  constructor
  · apply simulation_iff.mpr _ S c
    exact fun a b g e => ⟨1, .meet e.1 (.input (Or.inl rfl)) (.input (Or.inr rfl))⟩
  · exact simulation_iff.mpr cover S c

/-! Restart at a cut. H is the reusable stock, D is new material *and*
the results still owed by old-old interactions. No need to wait for a
saturated network before incorporating another theorem or waking a route. -/
section Restart
variable {H D : E → Prop}

/-- Only the premise of one pending interaction has to be active.
The other can be read from the old stock or itself be a new result. -/
inductive Active (R : Law E) (H D : E → Prop) : E → Prop where
  | wake {x : E} : D x → Active R H D x
  | left {a b c} : R a b c → Active R H D a → H b → Active R H D c
  | right {a b c} : R a b c → H a → Active R H D b → Active R H D c
  | both {a b c} : R a b c → Active R H D a → Active R H D b → Active R H D c

def Stock (H D : E → Prop) (a : E) := H a ∨ D a

theorem Active.backed (h : Active R H D x) : Can R (Stock H D) x := by
  induction h with
  | wake s => exact ⟨0,.input (Or.inr s)⟩
  | left e _ b a => exact Can.meet e a ⟨0,.input (Or.inl b)⟩
  | right e a _ b => exact Can.meet e ⟨0,.input (Or.inl a)⟩ b
  | both e _ _ a b => exact Can.meet e a b

/-- An exact cut criterion even with unfinished old work. It suffices to
account for old-old results, not for every proof tree that might use them. -/
theorem restart_iff :
    (∀ c, Can R (Stock H D) c ↔ H c ∨ Active R H D c) ↔
    (∀ a b c, R a b c → H a → H b → H c ∨ Active R H D c) := by
  constructor
  · intro all a b c e h g
    exact (all c).mp ⟨1,.meet e (.input (Or.inl h)) (.input (Or.inl g))⟩
  · intro old c
    constructor
    · rintro ⟨_,p⟩
      induction p with
      | input i => exact Or.imp_right Active.wake i
      | meet e _ _ a b =>
        rcases a with a|a <;> rcases b with b|b
        · exact old _ _ _ e a b
        · exact Or.inr (.right e a b)
        · exact Or.inr (.left e a b)
        · exact Or.inr (.both e a b)
    · rintro (h|h)
      · exact ⟨0,.input (Or.inl h)⟩
      · exact h.backed

/-- Special case where old joins have already been evaluated. D contains
new material and the old results still awaiting propagation. -/
theorem restart (paid : ∀ a b c, R a b c → H a → H b → H c ∨ D c) (c : E) :
    Can R (Stock H D) c ↔ H c ∨ Active R H D c :=
  restart_iff.mpr (fun a b g e x y => Or.imp_right Active.wake (paid a b g e x y)) c

/-- Restoring cold material, including the pending outputs, must be sound
for the *current* seed and must not lose the seed's original options. -/
theorem resume (back : ∀ a, Stock H D a → Can R S a)
    (retain : ∀ a, S a → Can R (Stock H D) a)
    (paid : ∀ a b c, R a b c → H a → H b → H c ∨ D c) (c : E) :
    Can R S c ↔ H c ∨ Active R H D c := by
  rw [← restart paid c]
  exact ⟨fun h => h.subst retain, fun h => h.subst back⟩

/-- A queued pair is not a proof. Its outputs enter the active front only
through the law and the *actual* two old inputs. A complementary index on
unprocessed input pairs therefore suffices even at a nonsaturated cut. -/
def front (R : Law E) (H D : E → Prop) (todo : E → E → Prop) (c : E) : Prop :=
  D c ∨ ∃ a b, H a ∧ H b ∧ todo a b ∧ R a b c

theorem queued {todo : E → E → Prop}
    (tracked : ∀ a b c, R a b c → H a → H b → H c ∨ todo a b) (c : E) :
    Can R (Stock H D) c ↔ H c ∨ Active R H (front R H D todo) c := by
  apply resume
  · rintro g (h | d | ⟨a,b,ha,hb,_,e⟩)
    · exact ⟨0,.input (Or.inl h)⟩
    · exact ⟨0,.input (Or.inr d)⟩
    · exact ⟨1,.meet e (.input (Or.inl ha)) (.input (Or.inl hb))⟩
  · rintro g (h | d)
    · exact ⟨0,.input (Or.inl h)⟩
    · exact ⟨0,.input (Or.inr (Or.inl d))⟩
  · intro a b g e ha hb
    exact (tracked a b g e ha hb).imp_right (fun t => Or.inr ⟨a,b,ha,hb,t,e⟩)

end Restart

/-! Instantiate the binary law in the existing open, witness-sensitive
semantics. Checked rules are ordinary packets. They can be composed before
a first witness exists. A partially filled joint demand creates a *new*
rule, carrying the actual choice of the shared argument. -/
namespace Proof
open Discovery

inductive Packet where
  | value {X : Type} (P : X → Prop) (x : X)
  | rule {X Y : Type} {P : X → Prop} {Q : Y → Prop} (r : Refinement P Q)

open Packet
variable {X Y Z : Type} {P : X → Prop} {Q : Y → Prop} {U : Z → Prop}
variable {B : X → Type} {C : ∀ x, B x → Prop} {N : List Link}

def bindLeft (r : Refinement U (joint P C)) (a : X) (ha : P a) :
    Refinement U (C a) where
  build b := r.build ⟨a,b⟩
  sound _ hb := r.sound _ ⟨ha,hb⟩

inductive Seed (N : List Link) : Packet → Prop where
  | start : Seed N (value ready ())
  | read {X Y : Type} {P : X → Prop} {Q : Y → Prop} (r : Refinement P Q) :
      link r ∈ N → Seed N (rule r)

inductive Meet : Packet → Packet → Packet → Prop where
  | use {X Y : Type} {P : X → Prop} {Q : Y → Prop} (r : Refinement P Q) (a : Y) :
      Meet (rule r) (value Q a) (value P (r.build a))
  | compose {X Y Z : Type} {P : X → Prop} {Q : Y → Prop} {U : Z → Prop}
      (r : Refinement P Q) (s : Refinement Q U) :
      Meet (rule r) (rule s) (rule (r.comp s))
  | join {X : Type} {B : X → Type} (A : X → Prop) (D : ∀ x, B x → Prop) (a : X) (b : B a) :
      Meet (value A a) (value (D a) b) (value (joint A D) ⟨a,b⟩)
  | bind {X Z : Type} {P : X → Prop} {U : Z → Prop} {B : X → Type} {C : ∀ x, B x → Prop}
      (r : Refinement U (joint P C)) (a : X) (ha : P a) :
      Meet (rule r) (value P a) (rule (bindLeft r a ha))

def Backed (N : List Link) : Packet → Prop
  | value A a => Offers N A a
  | rule r => Covered N r

theorem backed {p : Packet} (h : Can Meet (Seed N) p) : Backed N p := by
  obtain ⟨_,d⟩ := h
  induction d with
  | input h =>
    cases h with
    | start => exact Offers.unit
    | read r mem => exact fun _ y => Offers.apply r mem y
  | meet e _ _ a b =>
    cases e with
    | use r x => exact a x b
    | compose r s => exact fun x h => a _ (b x h)
    | join _ _ _ _ => exact Offers.both a b
    | bind r x h => exact fun _ y => a _ (Offers.both b y)

theorem can_iff {a : X} : Can Meet (Seed N) (value P a) ↔ Offers N P a := by
  refine ⟨fun h => backed h, fun h => ?_⟩
  induction h with
  | unit => exact ⟨0, .input .start⟩
  | apply r mem _ ih => exact Can.meet (.use r _) ⟨0,.input (.read r mem)⟩ ih
  | both _ _ a b => exact Can.meet (.join _ _ _ _) a b

theorem distributed {place : Packet → V → Prop} (w : Trace Meet (Seed N) place)
    (fair : w.Fair) (cover : ∀ a b c, Meet a b c → Can (routed Meet place) (pair a b) c)
    (a : X) : (∃ t, w.pub t (value P a)) ↔ Offers N P a :=
  (w.complete fair cover _).trans can_iff

/-- A finite distributed witness suffices. No fairness assumption, even
on a language admitting uncountably many different potential packets. -/
theorem finite_delivery {place : Packet → V → Prop}
    (cover : ∀ a b c, Meet a b c → Can (routed Meet place) (pair a b) c)
    (a : X) : Offers N P a ↔
      ∃ (w : Trace Meet (Seed N) place) (n : ℕ), w.FiniteLog ∧ w.pub n (value P a) := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := simulation_iff.mpr cover _ _ (can_iff.mpr h)
    obtain ⟨w,fw,hw⟩ := Trace.finite_iff.mp hd
    exact ⟨w,d,fw,hw⟩
  · rintro ⟨w,n,_,pub⟩
    apply can_iff.mp
    have sub : ∀ S z, Can (routed Meet place) S z → Can Meet S z :=
      simulation_iff.mpr (fun x y g e =>
        ⟨1,.meet e.1 (.input (Or.inl rfl)) (.input (Or.inr rfl))⟩)
    exact sub _ _ ⟨n,w.sound n _ pub⟩

end Proof

/-! A soluble comparison. A link i→j starts as one adjacent step.
Only its two endpoints ever see it. For the same endpoint query, what
does permitting *derived* links on the right of a join buy us? -/
namespace Chain

abbrev Edge := ℕ × ℕ
def unitEdge (p : Edge) := p.2 = p.1 + 1
def endpoint (p : Edge) (i : ℕ) := p.1 = i ∨ p.2 = i
def concatEdge (p q r : Edge) := p.2 = q.1 ∧ r = (p.1, q.2)
def compose := routed concatEdge endpoint
def extend (p q r : Edge) := compose p q r ∧ unitEdge q

private theorem adjacent (i j k : ℕ) : compose (i,j) (j,k) (i,k) :=
  ⟨⟨rfl,rfl⟩, j, Or.inr rfl, Or.inl rfl⟩

theorem linear {d : ℕ} {p : Edge} :
    Depth extend unitEdge d p ↔ p.1 < p.2 ∧ p.2 ≤ p.1 + (d+1) := by
  constructor
  · intro deriv
    induction deriv with
    | input e => unfold unitEdge at e; omega
    | meet e _ _ a _ =>
      rcases e with ⟨⟨⟨eq,rfl⟩,_⟩,u⟩
      unfold unitEdge at u
      dsimp
      omega
  · induction d generalizing p with
    | zero =>
      intro h
      exact .input (by unfold unitEdge; omega)
    | succ d ih =>
      rcases p with ⟨i,k⟩
      dsimp
      intro h
      by_cases one : k = i+1
      · exact .input one
      · exact .meet ⟨adjacent i (k-1) k, by unfold unitEdge; dsimp; omega⟩
          (ih (by dsimp; omega)) (.input (by unfold unitEdge; dsimp; omega))

theorem doubling {d : ℕ} {p : Edge} :
    Depth compose unitEdge d p ↔ p.1 < p.2 ∧ p.2 ≤ p.1 + 2^d := by
  constructor
  · intro deriv
    induction deriv with
    | @input p d e =>
      have pos : 0 < (2:ℕ)^d := Nat.pow_pos (by decide)
      unfold unitEdge at e
      omega
    | meet e _ _ a b =>
      rcases e with ⟨⟨eq,rfl⟩,_⟩
      rw [Nat.pow_succ]
      dsimp
      omega
  · induction d generalizing p with
    | zero =>
      intro h
      rw [Nat.pow_zero] at h
      exact .input (by unfold unitEdge; omega)
    | succ d ih =>
      rcases p with ⟨i,k⟩
      intro h
      rw [Nat.pow_succ] at h
      dsimp at h
      by_cases short : k ≤ i + 2^d
      · exact (ih (p:=(i,k)) ⟨h.1,short⟩).more (Nat.le_succ d)
      · have pos : 0 < (2:ℕ)^d := Nat.pow_pos (by decide)
        exact .meet (adjacent i (i+2^d) k) (ih (by dsimp; omega)) (ih (by dsimp; omega))

end Chain

/-! The price of matching late arrivals. The only initial offers are
independent yes/no facts. A single future query can select any one of
them by identity. Count *all* information accessible after the cut. -/
namespace Late
variable {I : Type}

inductive Item (I : Type) where
  | fact (i : I)
  | request (i : I)
  | answer

inductive Match : Item I → Item I → Item I → Prop where
  | atKey (i : I) : Match (.fact i) (.request i) .answer

def inputs (s : I → Bool) (j : I) : Item I → Prop
  | .fact i => s i = true
  | .request i => i = j
  | .answer => False

theorem lookup (s : I → Bool) (j : I) :
    Can Match (inputs s j) .answer ↔ s j = true := by
  have preserved {x : Item I} {d : ℕ} (h : Depth Match (inputs s j) d x) :
      inputs s j x ∨ (x = .answer ∧ s j = true) := by
    induction h with
    | input a => exact Or.inl a
    | meet e _ _ a b =>
      cases e with
      | atKey i =>
        simp only [inputs, reduceCtorEq, false_and, or_false] at a b
        exact Or.inr ⟨rfl, b ▸ a⟩
  constructor
  · rintro ⟨_,p⟩
    exact ((preserved p).resolve_left (by simp [inputs])).2
  · intro h
    exact ⟨1,.meet (.atKey j) (.input h) (.input (show j = j from rfl))⟩

/-- Already necessary for arbitrary *one-step* follow-ups. -/
theorem distinguish {M : Type} (save : (I → Bool) → M) (read : M → I → Prop)
    (ok : ∀ s j, read (save s) j ↔ Can Match (inputs s j) .answer) :
    Function.Injective save := by
  intro s t eq
  funext j
  have same : s j = true ↔ t j = true := by
    rw [← lookup, ← lookup, ← ok, ← ok, eq]
  cases h : s j <;> cases g : t j <;> simp_all

theorem states [Fintype I] {M : Type} [Fintype M]
    (save : (I → Bool) → M) (read : M → I → Prop)
    (ok : ∀ s j, read (save s) j ↔ Can Match (inputs s j) .answer) :
    2 ^ Fintype.card I ≤ Fintype.card M := by
  classical
  simpa only [Fintype.card_fun, Fintype.card_bool] using
    Fintype.card_le_of_injective save (distinguish save read ok)

theorem attained (s : I → Bool) (j : I) :
    (id s) j = true ↔ Can Match (inputs s j) .answer := (lookup s j).symm

end Late
end Ipse.Local
