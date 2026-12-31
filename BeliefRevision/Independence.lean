/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefRevision.Postulates
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Tactic.FinCases

/-!
# The postulates are independent

`contractionPostulate` and `revisionPostulate` list the eight postulates, so that one can speak of
all but one of them. `contraction_independent` shows that no postulate for contraction follows from
the other seven: for each there is a compact logic, a belief set and a function with which the other
seven hold and this one fails. `BeliefRevision.IndependenceRevision` does the same for revision.

The counterexamples use a small language, `Tagged.logic`. A formula is a finite set of worlds, the
worlds in which it is true, together with a tag that has no influence on its truth. The tags make it
possible that equivalent formulas are different, which extensionality `(K⁻6)`, `(K*6)` needs. If all
belief sets are given by sets of worlds, then the postulates are conditions on these sets that Lean
can check by computation.
-/

@[expose] public section

namespace BeliefRevision

open Logic

variable {F : Type*}

/-- The postulates `(K⁻1)`–`(K⁻8)`, numbered from `0`. -/
def contractionPostulate (L : Logic F) (K : Set F) (c : F → Set F) : Fin 8 → Prop :=
  ![∀ φ, L.IsTheory (c φ), ∀ φ, c φ ⊆ K, ∀ φ, φ ∉ K → c φ = K, ∀ φ, ¬ L.Provable φ → φ ∉ c φ,
    ∀ φ, K ⊆ L.expand (c φ) φ, ∀ φ ψ, L.Equivalent φ ψ → c φ = c ψ,
    ∀ φ ψ, c φ ∩ c ψ ⊆ c (L.and φ ψ), ∀ φ ψ, φ ∉ c (L.and φ ψ) → c (L.and φ ψ) ⊆ c φ]

/-- The postulates `(K*1)`–`(K*8)`, numbered from `0`. -/
def revisionPostulate (L : Logic F) (K : Set F) (r : F → Set F) : Fin 8 → Prop :=
  ![∀ φ, L.IsTheory (r φ), ∀ φ, φ ∈ r φ, ∀ φ, r φ ⊆ L.expand K φ,
    ∀ φ, L.neg φ ∉ K → L.expand K φ ⊆ r φ, ∀ φ, L.bot ∈ L.Cn (r φ) → L.Provable (L.neg φ),
    ∀ φ ψ, L.Equivalent φ ψ → r φ = r ψ, ∀ φ ψ, r (L.and φ ψ) ⊆ L.expand (r φ) ψ,
    ∀ φ ψ, L.neg ψ ∉ r φ → L.expand (r φ) ψ ⊆ r (L.and φ ψ)]

/-- A contraction is a function that satisfies each of the numbered postulates for contraction. -/
theorem isContraction_iff_forall {L : Logic F} {K : Set F} {c : F → Set F} :
    IsContraction L K c ↔ ∀ i, contractionPostulate L K c i :=
  ⟨fun h i => by
    fin_cases i
    exacts [h.closure, h.inclusion, h.vacuity, h.success, h.recovery, h.extensionality,
      h.conj_overlap, h.conj_inclusion],
  fun h => ⟨⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, h 6, h 7⟩⟩

/-- A revision is a function that satisfies each of the numbered postulates for revision. -/
theorem isRevision_iff_forall {L : Logic F} {K : Set F} {r : F → Set F} :
    IsRevision L K r ↔ ∀ i, revisionPostulate L K r i :=
  ⟨fun h i => by
    fin_cases i
    exacts [h.closure, h.success, h.inclusion, h.vacuity, h.consistency, h.extensionality,
      h.superexpansion, h.subexpansion],
  fun h => ⟨⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, h 6, h 7⟩⟩

/-! ### A finite language with tags -/

namespace Tagged

variable {W T : Type} [Fintype W] [DecidableEq W] (t : T)
  (tag : Finset W × T → Finset W × T → T)

/-- Formulas are finite sets of worlds with a tag. `t` is the tag of `⊥`, and `tag φ ψ` that of
`φ → ψ`. -/
def logic : Logic (Finset W × T) :=
  .ofSat (fun w φ => w ∈ φ.1) (∅, t) (fun φ ψ => (φ.1ᶜ ∪ ψ.1, tag φ ψ)) (by simp)
    (by simp [imp_iff_not_or])

/-- The formulas that are true in all worlds of `S`. -/
def theory (S : Finset W) : Set (Finset W × T) := {φ | S ⊆ φ.1}

variable {t tag} {φ ψ : Finset W × T} {R S : Finset W}

theorem mem_Cn {X : Set (Finset W × T)} :
    φ ∈ (logic t tag).Cn X ↔ ∀ w, (∀ ψ ∈ X, w ∈ ψ.1) → w ∈ φ.1 := Iff.rfl

theorem compact_logic : (logic (W := W) t tag).Compact := compact_ofSat

theorem isTheory_theory : (logic t tag).IsTheory (theory (T := T) S) :=
  isTheory_iff.mpr fun _ h w hw => h w fun _ hψ => hψ hw

omit [Fintype W] [DecidableEq W] in
theorem theory_subset [Nonempty T] : theory (T := T) R ⊆ theory S ↔ S ⊆ R :=
  ⟨fun h => h (a := (R, Classical.arbitrary T)) (Finset.Subset.refl R), fun h _ hφ => h.trans hφ⟩

omit [Fintype W] [DecidableEq W] in
theorem theory_inj [Nonempty T] : theory (T := T) R = theory S ↔ R = S := by
  rw [Set.Subset.antisymm_iff, theory_subset, theory_subset, Finset.Subset.antisymm_iff, and_comm]

theorem expand_theory : (logic t tag).expand (theory S) φ = theory (S ∩ φ.1) := by
  ext ψ
  rw [← isTheory_theory.imp_mem]
  change S ⊆ φ.1ᶜ ∪ ψ.1 ↔ S ∩ φ.1 ⊆ ψ.1
  simp only [Finset.subset_iff, Finset.mem_union, Finset.mem_compl, Finset.mem_inter]
  exact forall_congr' fun w => by tauto

theorem provable_iff : (logic t tag).Provable φ ↔ φ.1 = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  exact forall_congr' fun w => by simp

theorem equivalent_iff_fst : (logic t tag).Equivalent φ ψ ↔ φ.1 = ψ.1 := by
  rw [Equivalent, provable_iff, provable_iff]
  change φ.1ᶜ ∪ ψ.1 = _ ∧ ψ.1ᶜ ∪ φ.1 = _ ↔ _
  simp only [Finset.ext_iff, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true,
    ← forall_and]
  exact forall_congr' fun w => by tauto

/-- Conjunction in the tagged language, in computable form. -/
def conj (t : T) (tag : Finset W × T → Finset W × T → T) (φ ψ : Finset W × T) : Finset W × T :=
  (φ.1 ∩ ψ.1, tag (φ.1ᶜ ∪ ψ.1ᶜ, tag φ (ψ.1ᶜ, tag ψ (∅, t))) (∅, t))

theorem and_eq : (logic t tag).and φ ψ = conj t tag φ ψ := by
  simp [Logic.and, Logic.neg, logic, ofSat, conj]

theorem neg_fst : ((logic t tag).neg φ).1 = φ.1ᶜ := by simp [Logic.neg, logic, ofSat]

variable (t tag) in
/-- What the postulates for contraction say if `K` is the theory of `k` and `K ÷ φ` that of
`C φ`. -/
def ContractionCheck (k : Finset W) (C : Finset W × T → Finset W) : Fin 8 → Prop
  | 0 => True
  | 1 => ∀ φ, k ⊆ C φ
  | 2 => ∀ φ, ¬ k ⊆ φ.1 → C φ = k
  | 3 => ∀ φ, φ.1 ≠ Finset.univ → ¬ C φ ⊆ φ.1
  | 4 => ∀ φ, C φ ∩ φ.1 ⊆ k
  | 5 => ∀ φ ψ, φ.1 = ψ.1 → C φ = C ψ
  | 6 => ∀ φ ψ, C (conj t tag φ ψ) ⊆ C φ ∪ C ψ
  | 7 => ∀ φ ψ, ¬ C (conj t tag φ ψ) ⊆ φ.1 → C φ ⊆ C (conj t tag φ ψ)

variable (t tag) in
/-- What the postulates for revision say if `K` is the theory of `k` and `K * φ` that of `R φ`. -/
def RevisionCheck (k : Finset W) (R : Finset W × T → Finset W) : Fin 8 → Prop
  | 0 => True
  | 1 => ∀ φ, R φ ⊆ φ.1
  | 2 => ∀ φ, k ∩ φ.1 ⊆ R φ
  | 3 => ∀ φ, ¬ k ⊆ φ.1ᶜ → R φ ⊆ k ∩ φ.1
  | 4 => ∀ φ, R φ = ∅ → φ.1ᶜ = Finset.univ
  | 5 => ∀ φ ψ, φ.1 = ψ.1 → R φ = R ψ
  | 6 => ∀ φ ψ, R φ ∩ ψ.1 ⊆ R (conj t tag φ ψ)
  | 7 => ∀ φ ψ, ¬ R φ ⊆ ψ.1ᶜ → R (conj t tag φ ψ) ⊆ R φ ∩ ψ.1

instance [Fintype T] (k : Finset W) (C : Finset W × T → Finset W) (i : Fin 8) :
    Decidable (ContractionCheck t tag k C i) :=
  match i with
  | 0 => by dsimp only [ContractionCheck]; infer_instance
  | 1 => by dsimp only [ContractionCheck]; infer_instance
  | 2 => by dsimp only [ContractionCheck]; infer_instance
  | 3 => by dsimp only [ContractionCheck]; infer_instance
  | 4 => by dsimp only [ContractionCheck]; infer_instance
  | 5 => by dsimp only [ContractionCheck]; infer_instance
  | 6 => by dsimp only [ContractionCheck]; infer_instance
  | 7 => by dsimp only [ContractionCheck]; infer_instance

instance [Fintype T] (k : Finset W) (R : Finset W × T → Finset W) (i : Fin 8) :
    Decidable (RevisionCheck t tag k R i) :=
  match i with
  | 0 => by dsimp only [RevisionCheck]; infer_instance
  | 1 => by dsimp only [RevisionCheck]; infer_instance
  | 2 => by dsimp only [RevisionCheck]; infer_instance
  | 3 => by dsimp only [RevisionCheck]; infer_instance
  | 4 => by dsimp only [RevisionCheck]; infer_instance
  | 5 => by dsimp only [RevisionCheck]; infer_instance
  | 6 => by dsimp only [RevisionCheck]; infer_instance
  | 7 => by dsimp only [RevisionCheck]; infer_instance

omit [Fintype W] in
theorem theory_inter_subset [Nonempty T] {Q : Finset W} :
    theory (T := T) Q ∩ theory R ⊆ theory S ↔ S ⊆ Q ∪ R :=
  ⟨fun h => h (a := (Q ∪ R, Classical.arbitrary T))
    ⟨Finset.subset_union_left, Finset.subset_union_right⟩,
    fun h _ hφ => h.trans (Finset.union_subset hφ.1 hφ.2)⟩

theorem contractionCheck_iff {k : Finset W} {C : Finset W × T → Finset W} (i : Fin 8) :
    ContractionCheck t tag k C i ↔
      contractionPostulate (logic t tag) (theory k) (fun φ => theory (C φ)) i := by
  have : Nonempty T := ⟨t⟩
  fin_cases i
  · exact iff_of_true trivial fun _ => isTheory_theory
  · exact forall_congr' fun φ => theory_subset.symm
  · exact forall_congr' fun φ => imp_congr_right fun _ => theory_inj.symm
  · exact forall_congr' fun φ => imp_congr (not_congr provable_iff.symm) Iff.rfl
  · refine forall_congr' fun φ => ?_
    rw [expand_theory, theory_subset]
  · exact forall₂_congr fun φ ψ => imp_congr equivalent_iff_fst.symm theory_inj.symm
  · refine forall₂_congr fun φ ψ => ?_
    rw [and_eq, theory_inter_subset]
  · refine forall₂_congr fun φ ψ => ?_
    rw [and_eq, theory_subset]
    rfl

theorem revisionCheck_iff {k : Finset W} {R : Finset W × T → Finset W} (i : Fin 8) :
    RevisionCheck t tag k R i ↔
      revisionPostulate (logic t tag) (theory k) (fun φ => theory (R φ)) i := by
  have : Nonempty T := ⟨t⟩
  have hneg : ∀ (S : Finset W) (φ : Finset W × T),
      (logic t tag).neg φ ∈ theory (T := T) S ↔ S ⊆ φ.1ᶜ := fun S φ => by
    rw [← neg_fst (t := t) (tag := tag)]; rfl
  fin_cases i
  · exact iff_of_true trivial fun _ => isTheory_theory
  · exact forall_congr' fun φ => Iff.rfl
  · refine forall_congr' fun φ => ?_
    rw [expand_theory, theory_subset]
  · refine forall_congr' fun φ => imp_congr (not_congr (hneg k φ).symm) ?_
    rw [expand_theory, theory_subset]
  · refine forall_congr' fun φ => ?_
    rw [isTheory_theory.Cn_eq, provable_iff, neg_fst]
    exact imp_congr Finset.subset_empty.symm Iff.rfl
  · exact forall₂_congr fun φ ψ => imp_congr equivalent_iff_fst.symm theory_inj.symm
  · refine forall₂_congr fun φ ψ => ?_
    rw [and_eq, expand_theory, theory_subset]
  · refine forall₂_congr fun φ ψ => imp_congr (not_congr (hneg _ ψ).symm) ?_
    rw [and_eq, expand_theory, theory_subset]

/-! ### Counterexamples for contraction -/

/-- The tag of a conjunction is that of the first member if this is `{0}` or the second member is a
tautology, and otherwise that of the second. -/
def pickTag (φ ψ : Finset (Fin 3) × Bool) : Bool := if φ.1 = {0} ∨ ψ.1 = ∅ then φ.2 else ψ.2

/-- For each `(K⁻i)` with `i > 1` a function that violates it alone. The belief set is given by the
world `0`, in one case by the worlds `0` and `1`. Read `C φ` as the worlds that are possible after
`φ` has been given up. -/
theorem contraction_examples (i : Fin 8) (hi : i ≠ 0) :
    ∃ (n : ℕ) (T : Type) (t : T) (tag : Finset (Fin n) × T → Finset (Fin n) × T → T)
      (k : Finset (Fin n)) (C : Finset (Fin n) × T → Finset (Fin n)),
      ¬ ContractionCheck t tag k C i ∧ ∀ j ≠ i, ContractionCheck t tag k C j := by
  fin_cases i
  · exact absurd rfl hi
  · -- giving up a tautology leads to the inconsistent belief set
    exact ⟨3, Unit, (), fun _ _ => (), {0}, fun φ => if φ.1 = .univ then ∅ else
      if 0 ∈ φ.1 then insert 0 φ.1ᶜ else {0}, by decide +kernel⟩
  · -- beliefs are lost even if `φ` was not believed
    exact ⟨3, Unit, (), fun _ _ => (), {0}, fun φ => insert 0 φ.1ᶜ, by decide +kernel⟩
  · -- nothing is ever given up
    exact ⟨3, Unit, (), fun _ _ => (), {0}, fun _ => {0}, by decide +kernel⟩
  · -- with `φ` everything else is given up
    exact ⟨3, Unit, (), fun _ _ => (), {0}, fun φ =>
      if 0 ∈ φ.1 ∧ φ.1 ≠ .univ then .univ else {0}, by decide +kernel⟩
  · -- the tag decides which world becomes possible
    exact ⟨3, Bool, false, pickTag, {0}, fun φ => if φ.1 = {0} then
      (if φ.2 then {0, 1} else {0, 2}) else if 0 ∈ φ.1 then insert 0 φ.1ᶜ else {0},
      by decide +kernel⟩
  · -- all worlds without `φ` become possible, except that `1` is preferred to `2` if only these two
    -- are available
    exact ⟨4, Unit, (), fun _ _ => (), {0}, fun φ => if φ.1 = {0, 3} then {0, 1} else
      if 0 ∈ φ.1 then insert 0 φ.1ᶜ else {0}, by decide +kernel⟩
  · -- all worlds without `φ` become possible, except that `1` is preferred if all are available
    exact ⟨4, Unit, (), fun _ _ => (), {0}, fun φ => if φ.1 = {0} then {0, 1} else
      if 0 ∈ φ.1 then insert 0 φ.1ᶜ else {0}, by decide +kernel⟩

end Tagged

open Tagged

/-- No postulate for contraction follows from the other seven. -/
theorem contraction_independent (i : Fin 8) :
    ∃ (F : Type) (L : Logic F) (K : Set F) (c : F → Set F), L.Compact ∧ L.IsTheory K ∧
      ¬ contractionPostulate L K c i ∧ ∀ j ≠ i, contractionPostulate L K c j := by
  by_cases hi : i = 0
  · subst hi
    -- the belief set is given by the world `0` out of two, and giving up `{0}` leaves nothing, not
    -- even the tautologies
    have hK : (logic () fun _ _ => ()).IsTheory (theory (W := Fin 2) (T := Unit) {0}) :=
      isTheory_theory
    refine ⟨_, logic () fun _ _ => (), theory {0}, fun φ => if φ.1 = {0} then ∅ else theory {0},
      compact_logic, hK, fun h => ?_, fun j hj => ?_⟩
    · have := isTheory_iff.mp (h ({0}, ())) (.univ, ()) fun w _ => Finset.mem_univ w
      simp at this
    · have h₁ : ∀ S : Finset (Fin 2), {0} ⊆ S → S ≠ {0} → S = .univ := by decide
      have h₂ : ∀ S T : Finset (Fin 2), S ∩ T = {0} → S = {0} ∨ T = {0} := by decide
      have hsub : ∀ S : Finset (Fin 2),
          (if S = {0} then ∅ else theory {0} : Set (Finset (Fin 2) × Unit)) ⊆
            theory {0} := fun S => by
        split_ifs <;> simp
      fin_cases j
      · exact absurd rfl hj
      · exact fun φ => hsub φ.1
      · exact fun φ h => ite_eq_right fun (h' : φ.1 = {0}) => h h'.symm.subset
      · intro φ h hφ
        dsimp only at hφ
        split_ifs at hφ with h'
        · exact hφ
        · exact h (provable_iff.mpr (h₁ _ hφ h'))
      · intro φ
        dsimp only
        split_ifs with h
        · intro ψ hψ w hw
          have : w ∈ φ.1 := hw φ (Set.mem_insert φ ∅)
          exact hψ (h ▸ this)
        · exact subset_expand
      · intro φ ψ h
        dsimp only
        rw [equivalent_iff_fst.mp h]
      · intro φ ψ χ hχ
        dsimp only at hχ ⊢
        rw [and_eq]
        split_ifs with h
        · rcases h₂ _ _ h with h' | h'
          · simpa [h'] using hχ.1
          · simpa [h'] using hχ.2
        · exact hsub φ.1 (by simpa using hχ.1)
      · intro φ ψ h
        dsimp only at h ⊢
        rw [and_eq] at h ⊢
        by_cases hφ : φ.1 = {0}
        · rw [ite_eq_left hφ]
          split_ifs at h ⊢ with h'
          · rfl
          · exact absurd (show {0} ⊆ φ.1 from hφ.symm.subset) h
        · rw [ite_eq_right hφ]
          exact hsub (conj () (fun _ _ => ()) φ ψ).1
  · obtain ⟨n, T, t, tag, k, C, h, h'⟩ := contraction_examples i hi
    exact ⟨_, logic t tag, theory k, fun φ => theory (C φ), compact_logic, isTheory_theory,
      fun hn => h ((contractionCheck_iff i).mpr hn),
      fun j hj => (contractionCheck_iff j).mp (h' j hj)⟩

end BeliefRevision
