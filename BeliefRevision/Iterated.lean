/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefRevision.Grove

/-!
# Iterated revision

The AGM postulates say little about how one revision bears on the next. Darwiche and Pearl add four
postulates, and let revision act on *epistemic states*, which can carry more than the current
beliefs.

Here a proposition is a set of worlds, which for finitely many atoms is the same as a formula up to
equivalence. There is a type `E` of states, `bel e` is the set of worlds that are possible for all
that is believed in `e`, and `op e A` is the state after revision by `A`.

* `IsStateRevision`: the postulates of Katsuno and Mendelzon in the form that Darwiche and Pearl
  give them for epistemic states; `isStateRevision_iff` is the representation by total preorders.
* `DP1`–`DP4`: the postulates (C1)–(C4); `dp1_iff`–`dp4_iff`: the conditions (CR1)–(CR4) on the
  preorders to which they correspond.
* `State.lexicographic`, `State.natural`: Nayak's and Boutilier's operators. Both satisfy all four.
* `not_dp2_of_beliefSet`: with belief sets in place of states, (C2) contradicts the AGM postulates.

## References

* A. Darwiche, J. Pearl, *On the logic of iterated belief revision*, Artificial Intelligence 89
  (1997)
* C. Boutilier, *Iterated revision and minimal change of conditional beliefs*, Journal of
  Philosophical Logic 25 (1996)
* A. C. Nayak, *Iterated belief change based on epistemic entrenchment*, Erkenntnis 41 (1994)
* M. Freund, D. Lehmann, *Belief revision and rational inference*, Technical Report TR-94-16,
  Leibniz Center for Research in Computer Science, Hebrew University (1994)
-/

@[expose] public section

namespace BeliefRevision

variable {W E : Type*}

/-- The postulates for revision of epistemic states, for propositions as sets of worlds. That
equivalent formulas have the same effect holds automatically. -/
structure IsStateRevision (bel : E → Set W) (op : E → Set W → E) : Prop where
  /-- (R*1): the new information is accepted. -/
  success : ∀ e A, bel (op e A) ⊆ A
  /-- (R*2): information that is compatible with the beliefs is added to them. -/
  vacuity : ∀ e A, (bel e ∩ A).Nonempty → bel (op e A) = bel e ∩ A
  /-- (R*3): consistent information leads to consistent beliefs. -/
  consistency : ∀ e A, A.Nonempty → (bel (op e A)).Nonempty
  /-- (R*5). -/
  superexpansion : ∀ e A B, bel (op e A) ∩ B ⊆ bel (op e (A ∩ B))
  /-- (R*6). -/
  subexpansion : ∀ e A B, (bel (op e A) ∩ B).Nonempty → bel (op e (A ∩ B)) ⊆ bel (op e A) ∩ B

/-- A faithful assignment represents the operator: each state has a total preorder on the worlds,
faithful to its beliefs, and the beliefs after revision by `A` are the minimal elements of `A`. -/
structure Represents (bel : E → Set W) (op : E → Set W → E) (le : E → W → W → Prop) : Prop where
  /-- Each state has a total preorder. -/
  isTotalPreorder : ∀ e, IsTotalPreorder (le e)
  /-- The order is faithful to the beliefs of the state. -/
  faithful : ∀ e, Faithful (bel e) (le e)
  /-- Revision selects the most plausible worlds. -/
  bel_op : ∀ e A, bel (op e A) = minimals (le e) A

/-- With finitely many worlds, an operator satisfies the postulates if and only if it is represented
by a faithful assignment. -/
theorem isStateRevision_iff [Finite W] {bel : E → Set W} {op : E → Set W → E} :
    IsStateRevision bel op ↔ ∃ le, Represents bel op le := by
  constructor
  · intro h
    have hc : ∀ e, IsChoice id (fun A => bel (op e A)) (· ∪ ·) (· ∩ ·) := fun e =>
      { sup := fun _ _ => rfl
        inf := fun _ _ => rfl
        subset := h.success e
        nonempty := h.consistency e
        congr := fun _ _ h => congrArg (fun A => bel (op e A)) h
        inter := fun A B hne => (h.subexpansion e A B hne).antisymm (h.superexpansion e A B) }
    refine ⟨fun e => sphereLE id fun A => bel (op e A), fun e => (hc e).isTotalPreorder,
      fun e => ?_, fun e A => ((hc e).minimals_eq A).symm⟩
    rcases (bel e).eq_empty_or_nonempty with hb | hb
    · exact fun a ha => absurd (hb ▸ ha) (Set.notMem_empty a)
    · have := (hc e).faithful (i := Set.univ) rfl
      rwa [h.vacuity e _ (by rwa [Set.inter_univ]), Set.inter_univ] at this
  · rintro ⟨le, h⟩
    refine ⟨fun e A => ?_, fun e A hne => ?_, fun e A hne => ?_, fun e A B => ?_,
      fun e A B hne => ?_⟩
    · rw [h.bel_op]; exact minimals_subset
    · rw [h.bel_op, (h.faithful e).minimals_eq hne]
    · rw [h.bel_op]; exact (h.isTotalPreorder e).minimals_nonempty (Set.toFinite A) hne
    · rw [h.bel_op, h.bel_op]; exact minimals_inter_subset
    · rw [h.bel_op] at hne
      rw [h.bel_op, h.bel_op, (h.isTotalPreorder e).minimals_inter hne]

/-! ### The postulates of Darwiche and Pearl -/

section DP

variable (bel : E → Set W) (op : E → Set W → E)

/-- (C1): if the later information `B` implies the earlier `A`, then `A` makes no difference. -/
def DP1 : Prop := ∀ e A B, B ⊆ A → bel (op (op e A) B) = bel (op e B)

/-- (C2): if the later information `B` contradicts the earlier `A`, then `A` makes no difference. -/
def DP2 : Prop := ∀ e A B, B ⊆ Aᶜ → bel (op (op e A) B) = bel (op e B)

/-- (C3): if `A` would be believed after revision by `B`, it still is if `A` was learned before. -/
def DP3 : Prop := ∀ e A B, bel (op e B) ⊆ A → bel (op (op e A) B) ⊆ A

/-- (C4): if `A` would not be rejected after revision by `B`, it still is not if `A` was learned
before. -/
def DP4 : Prop := ∀ e A B, ¬ bel (op e B) ⊆ Aᶜ → ¬ bel (op (op e A) B) ⊆ Aᶜ

variable {bel op} {le : E → W → W → Prop}

/-- Of two worlds, `a` is minimal iff it is at least as plausible as `b`. -/
theorem IsTotalPreorder.mem_minimals_pair {r : W → W → Prop} (hr : IsTotalPreorder r) (a b : W) :
    a ∈ minimals r {a, b} ↔ r a b := by
  rw [hr.mem_minimals]
  simp [hr.refl]

/-- (C1) corresponds to (CR1): revision by `A` keeps the order among the worlds in `A`. -/
theorem dp1_iff (h : Represents bel op le) :
    DP1 bel op ↔ ∀ e A, ∀ a ∈ A, ∀ b ∈ A, le (op e A) a b ↔ le e a b := by
  constructor
  · intro hC e A a ha b hb
    rw [← (h.isTotalPreorder _).mem_minimals_pair, ← (h.isTotalPreorder e).mem_minimals_pair,
      ← h.bel_op, ← h.bel_op, hC e A _ (Set.pair_subset ha hb)]
  · intro hC e A B hB
    rw [h.bel_op, h.bel_op]
    ext a
    rw [(h.isTotalPreorder _).mem_minimals, (h.isTotalPreorder _).mem_minimals]
    exact and_congr_right fun ha => forall₂_congr fun b hb => hC e A a (hB ha) b (hB hb)

/-- (C2) corresponds to (CR2): revision by `A` keeps the order among the worlds outside `A`. -/
theorem dp2_iff (h : Represents bel op le) :
    DP2 bel op ↔ ∀ e A, ∀ a ∉ A, ∀ b ∉ A, le (op e A) a b ↔ le e a b := by
  constructor
  · intro hC e A a ha b hb
    rw [← (h.isTotalPreorder _).mem_minimals_pair, ← (h.isTotalPreorder e).mem_minimals_pair,
      ← h.bel_op, ← h.bel_op, hC e A _ (Set.pair_subset ha hb)]
  · intro hC e A B hB
    rw [h.bel_op, h.bel_op]
    ext a
    rw [(h.isTotalPreorder _).mem_minimals, (h.isTotalPreorder _).mem_minimals]
    exact and_congr_right fun ha => forall₂_congr fun b hb => hC e A a (hB ha) b (hB hb)

/-- (C3) corresponds to (CR3): a world in `A` that is strictly more plausible than a world outside
`A` stays so when `A` is learned. -/
theorem dp3_iff [Finite W] (h : Represents bel op le) :
    DP3 bel op ↔ ∀ e A, ∀ a ∈ A, ∀ b ∉ A, ¬ le e b a → ¬ le (op e A) b a := by
  constructor
  · intro hC e A a ha b hb hlt hle
    refine hb (hC e A {b, a} ?_ ?_)
    · rw [h.bel_op]
      rintro x ⟨rfl | rfl, hx⟩
      · exact absurd (((h.isTotalPreorder e).mem_minimals_pair x a).mp ⟨.inl rfl, hx⟩) hlt
      · exact ha
    · rw [h.bel_op]
      exact ((h.isTotalPreorder _).mem_minimals_pair b a).mpr hle
  · intro hC e A B hB b hb
    rw [h.bel_op] at hB hb
    by_contra hbA
    obtain ⟨a, ha⟩ := (h.isTotalPreorder e).minimals_nonempty (Set.toFinite B) ⟨b, hb.1⟩
    refine hC e A a (hB ha) b hbA (fun hle => hbA (hB ?_))
      (((h.isTotalPreorder _).mem_minimals.mp hb).2 a ha.1)
    exact (h.isTotalPreorder e).mem_minimals.mpr ⟨hb.1, fun x hx =>
      (h.isTotalPreorder e).trans hle (((h.isTotalPreorder e).mem_minimals.mp ha).2 x hx)⟩

/-- (C4) corresponds to (CR4): a world in `A` that is at least as plausible as a world outside `A`
stays so when `A` is learned. -/
theorem dp4_iff [Finite W] (h : Represents bel op le) :
    DP4 bel op ↔ ∀ e A, ∀ a ∈ A, ∀ b ∉ A, le e a b → le (op e A) a b := by
  constructor
  · intro hC e A a ha b hb hle
    have := hC e A {a, b} fun hsub => by
      rw [h.bel_op] at hsub
      exact hsub (((h.isTotalPreorder e).mem_minimals_pair a b).mpr hle) ha
    rw [h.bel_op] at this
    obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp this
    obtain rfl : x = a := hx.1.resolve_right fun hxb => hxA (hxb ▸ hb)
    exact ((h.isTotalPreorder _).mem_minimals_pair x b).mp hx
  · intro hC e A B hB hsub
    rw [h.bel_op] at hB hsub
    obtain ⟨a, ha, haA⟩ := Set.not_subset.mp hB
    rw [Set.mem_compl_iff, not_not] at haA
    obtain ⟨b, hb⟩ := (h.isTotalPreorder (op e A)).minimals_nonempty (Set.toFinite B) ⟨a, ha.1⟩
    have hab := hC e A a haA b (hsub hb) (((h.isTotalPreorder e).mem_minimals.mp ha).2 b hb.1)
    refine hsub (?_ : a ∈ minimals (le (op e A)) B) haA
    exact (h.isTotalPreorder _).mem_minimals.mpr ⟨ha.1, fun x hx => (h.isTotalPreorder _).trans hab
      (((h.isTotalPreorder _).mem_minimals.mp hb).2 x hx)⟩

/-- If a state is no more than a belief set and there are at least three worlds, then no operator
with the postulates satisfies (C2). That (C2) contradicts the AGM postulates was shown by Freund and
Lehmann. This is why Darwiche and Pearl turn to epistemic states. -/
theorem not_dp2_of_beliefSet {op : Set W → Set W → Set W} (h : IsStateRevision id op)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ DP2 id op := by
  intro hC
  -- after revision by `{c}` it is forgotten whether `a` or `b` was believed
  have hc : ∀ k, op k {c} = {c} := fun k =>
    (Set.subset_singleton_iff_eq.mp (h.success k {c})).resolve_left
      (h.consistency k {c} (Set.singleton_nonempty c)).ne_empty
  have hsub : ({a, b} : Set W) ⊆ {c}ᶜ := Set.pair_subset hac hbc
  have ha : op {a} {a, b} = {a} := by simpa using h.vacuity {a} {a, b} ⟨a, rfl, .inl rfl⟩
  have hb : op {b} {a, b} = {b} := by simpa using h.vacuity {b} {a, b} ⟨b, rfl, .inr rfl⟩
  have h₁ := hC {a} {c} {a, b} hsub
  have h₂ := hC {b} {c} {a, b} hsub
  simp only [id, hc] at h₁ h₂
  exact hab (Set.singleton_injective (ha.symm.trans (h₁.symm.trans (h₂.trans hb))))

end DP

/-! ### Two operators on plausibility orders -/

/-- An epistemic state given by a plausibility order. The beliefs are the most plausible worlds, or
the state is inconsistent. -/
structure State (W : Type*) where
  /-- The worlds that are possible for all that is believed. -/
  bel : Set W
  /-- The plausibility order. -/
  le : W → W → Prop
  /-- It is a total preorder. -/
  isTotalPreorder : IsTotalPreorder le
  /-- It is faithful to the beliefs. -/
  faithful : Faithful bel le

namespace State

variable {e : State W} {A : Set W} {a b : W}

/-- Lexicographic revision (Nayak): all worlds in `A` become more plausible than all others. Within
`A` and outside `A` the order stays as it was. -/
def lexicographic (e : State W) (A : Set W) : State W where
  bel := minimals e.le A
  le a b := (a ∈ A ∧ b ∉ A) ∨ ((a ∈ A ↔ b ∈ A) ∧ e.le a b)
  isTotalPreorder.total a b := by have := e.isTotalPreorder.total a b; tauto
  isTotalPreorder.trans {a b c} hab hbc := by
    have := e.isTotalPreorder.trans (a := a) (b := b) (c := c); tauto
  faithful a ha b := by
    have ha' := e.isTotalPreorder.mem_minimals.mp ha
    refine ⟨?_, fun hb => ?_⟩
    · by_cases hbA : b ∈ A
      · exact .inr ⟨iff_of_true ha.1 hbA, ha'.2 b hbA⟩
      · exact .inl ⟨ha.1, hbA⟩
    · rintro (h | ⟨h, hle⟩)
      · exact h.2 ha.1
      · exact hb <| e.isTotalPreorder.mem_minimals.mpr
          ⟨h.mpr ha.1, fun c hc => e.isTotalPreorder.trans hle (ha'.2 c hc)⟩

/-- Natural revision (Boutilier): the most plausible worlds in `A` become the most plausible worlds
of all. Otherwise the order stays as it was. -/
def natural (e : State W) (A : Set W) : State W where
  bel := minimals e.le A
  le a b := a ∈ minimals e.le A ∨ (b ∉ minimals e.le A ∧ e.le a b)
  isTotalPreorder.total a b := by have := e.isTotalPreorder.total a b; tauto
  isTotalPreorder.trans {a b c} hab hbc := by
    have := e.isTotalPreorder.trans (a := a) (b := b) (c := c); tauto
  faithful a ha b := ⟨.inl ha, fun hb h => h.elim hb fun h => h.1 ha⟩

/-- Lexicographic revision is represented by a faithful assignment, the orders themselves. -/
theorem represents_lexicographic : Represents bel (lexicographic (W := W)) le :=
  ⟨isTotalPreorder, faithful, fun _ _ => rfl⟩

/-- Natural revision is represented by a faithful assignment, the orders themselves. -/
theorem represents_natural : Represents bel (natural (W := W)) le :=
  ⟨isTotalPreorder, faithful, fun _ _ => rfl⟩

/-- Lexicographic revision satisfies the basic postulates and all four of Darwiche and Pearl. -/
theorem lexicographic_darwichePearl [Finite W] :
    IsStateRevision bel (lexicographic (W := W)) ∧ DP1 bel (lexicographic (W := W)) ∧
      DP2 bel (lexicographic (W := W)) ∧ DP3 bel (lexicographic (W := W)) ∧
      DP4 bel (lexicographic (W := W)) := by
  refine ⟨isStateRevision_iff.mpr ⟨le, represents_lexicographic⟩,
    (dp1_iff represents_lexicographic).mpr fun e A a ha b hb => ?_,
    (dp2_iff represents_lexicographic).mpr fun e A a ha b hb => ?_,
    (dp3_iff represents_lexicographic).mpr fun e A a ha b hb _ => ?_,
    (dp4_iff represents_lexicographic).mpr fun e A a ha b hb _ => .inl ⟨ha, hb⟩⟩
  all_goals simp only [lexicographic]; tauto

/-- Natural revision satisfies the basic postulates and all four of Darwiche and Pearl. -/
theorem natural_darwichePearl [Finite W] :
    IsStateRevision bel (natural (W := W)) ∧ DP1 bel (natural (W := W)) ∧
      DP2 bel (natural (W := W)) ∧ DP3 bel (natural (W := W)) ∧
      DP4 bel (natural (W := W)) := by
  refine ⟨isStateRevision_iff.mpr ⟨le, represents_natural⟩,
    (dp1_iff represents_natural).mpr fun e A a ha b hb => ?_,
    (dp2_iff represents_natural).mpr fun e A a ha b hb => ?_,
    (dp3_iff represents_natural).mpr fun e A a ha b hb h => ?_,
    (dp4_iff represents_natural).mpr fun e A a ha b hb h => .inr ⟨fun h => hb h.1, h⟩⟩
  · refine ⟨fun h => h.elim (fun h => ?_) And.right, fun h => ?_⟩
    · exact (e.isTotalPreorder.mem_minimals.mp h).2 b hb
    · by_cases hbm : b ∈ minimals e.le A
      · exact .inl <| e.isTotalPreorder.mem_minimals.mpr ⟨ha, fun c hc =>
          e.isTotalPreorder.trans h ((e.isTotalPreorder.mem_minimals.mp hbm).2 c hc)⟩
      · exact .inr ⟨hbm, h⟩
  · exact ⟨fun h => h.elim (fun h => absurd h.1 ha) And.right, fun h => .inr ⟨fun h => hb h.1, h⟩⟩
  · exact fun hle => hle.elim (fun h => hb h.1) fun hle => h hle.2

end State

end BeliefRevision
