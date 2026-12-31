/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefRevision.Independence

/-!
# The postulates for revision are independent

`revision_independent` shows that none of the postulates `(K*1)`–`(K*8)` follows from the other
seven. The method is that of `BeliefRevision.Independence`.

Closure under consequence is nearly redundant. By `(K*5)`, `(K*6)` and `(K*8)` with `ψ = ⊤`, the
result of a revision by any satisfiable formula is closed: `isTheory_of_subexpansion`. So the
function for `(K*1)` differs from a revision function in the revision by contradictions only.
-/

@[expose] public section

namespace BeliefRevision

open Logic

/-- Closure under consequence follows from other postulates, unless `φ` is a contradiction. -/
theorem isTheory_of_subexpansion {F : Type*} {L : Logic F} {r : F → Set F} {φ : F}
    (consistency : L.bot ∈ L.Cn (r φ) → L.Provable (L.neg φ))
    (extensionality : ∀ ψ, L.Equivalent φ ψ → r φ = r ψ)
    (subexpansion : ∀ ψ, L.neg ψ ∉ r φ → L.expand (r φ) ψ ⊆ r (L.and φ ψ))
    (h : ¬ L.Provable (L.neg φ)) : L.IsTheory (r φ) := by
  have hn : L.neg L.top ∉ r φ := fun hn =>
    h (consistency (isTheory_Cn.mp (subset_Cn hn) isTheory_Cn.top_mem))
  have hsub := subexpansion L.top hn
  have heq : r φ = r (L.and φ L.top) :=
    extensionality _ (equivalent_iff.mpr fun X hX => by simp [hX.and_mem, hX.top_mem])
  rw [← heq] at hsub
  exact isTheory_iff.mpr fun χ hχ => hsub (Cn_mono (Set.subset_insert _ _) hχ)

namespace Tagged

/-! ### Counterexamples for revision -/

/-- For each `(K*i)` with `i > 1` a function that violates it alone. -/
theorem revision_examples (i : Fin 8) (hi : i ≠ 0) :
    ∃ (n : ℕ) (T : Type) (t : T) (tag : Finset (Fin n) × T → Finset (Fin n) × T → T)
      (k : Finset (Fin n)) (R : Finset (Fin n) × T → Finset (Fin n)),
      ¬ RevisionCheck t tag k R i ∧ ∀ j ≠ i, RevisionCheck t tag k R j := by
  fin_cases i
  · exact absurd rfl hi
  · -- all new information is ignored
    exact ⟨3, Unit, (), fun _ _ => (), {0}, fun _ => {0}, by decide +kernel⟩
  · -- one possible world is singled out without a reason
    exact ⟨3, Unit, (), fun _ _ => (), {0, 1}, fun φ => if 0 ∈ φ.1 then {0} else
      if 1 ∈ φ.1 then {1} else φ.1, by decide +kernel⟩
  · -- all old beliefs are given up
    exact ⟨3, Unit, (), fun _ _ => (), {0}, fun φ => φ.1, by decide +kernel⟩
  · -- no old belief is given up
    exact ⟨3, Unit, (), fun _ _ => (), {0}, fun φ => {0} ∩ φ.1, by decide +kernel⟩
  · -- the tag decides which of two worlds is preferred
    exact ⟨3, Bool, false, fun φ _ => φ.2, {0}, fun φ => if 0 ∈ φ.1 then {0} else
      if φ.1 = {1, 2} then (if φ.2 then {1} else {2}) else φ.1, by decide +kernel⟩
  · -- `1` is preferred to `2` only if these two are the choice
    exact ⟨4, Unit, (), fun _ _ => (), {0}, fun φ => if 0 ∈ φ.1 then {0} else
      if φ.1 = {1, 2} then {1} else φ.1, by decide +kernel⟩
  · -- `1` is preferred only if `1`, `2` and `3` are the choice
    exact ⟨4, Unit, (), fun _ _ => (), {0}, fun φ => if 0 ∈ φ.1 then {0} else
      if φ.1 = {1, 2, 3} then {1} else φ.1, by decide +kernel⟩

end Tagged

open Tagged

/-- No postulate for revision follows from the other seven. -/
theorem revision_independent (i : Fin 8) :
    ∃ (F : Type) (L : Logic F) (K : Set F) (r : F → Set F), L.Compact ∧ L.IsTheory K ∧
      ¬ revisionPostulate L K r i ∧ ∀ j ≠ i, revisionPostulate L K r j := by
  by_cases hi : i = 0
  · subst hi
    -- there is one world, and it is possible; revision by a contradiction gives the contradictions
    -- and all formulas with the tag `false`, among them all negations
    have huniv : ∀ S : Finset (Fin 1), S ≠ ∅ → S = .univ := by decide
    refine ⟨_, logic false fun _ _ => false, theory .univ,
      fun φ => if φ.1 = ∅ then {χ : Finset (Fin 1) × Bool | χ.2 = false ∨ χ.1 = ∅}
        else theory .univ, compact_logic, isTheory_theory, fun h => ?_, fun j hj => ?_⟩
    · have := isTheory_iff.mp (h (∅, false)) (.univ, true) fun w _ => Finset.mem_univ w
      simp at this
    · fin_cases j
      · exact absurd rfl hj
      · intro φ
        dsimp only
        split_ifs with h
        · exact .inr h
        · exact (huniv _ h).symm.subset
      · intro φ
        dsimp only
        split_ifs with h
        · rw [expand_theory, h]
          exact fun _ _ => (Finset.inter_empty _).subset.trans (Finset.empty_subset _)
        · exact subset_expand
      · intro φ h
        dsimp only
        split_ifs with h'
        · refine absurd (?_ : Finset.univ ⊆ ((logic false fun _ _ => false).neg φ).1) h
          rw [neg_fst, h', Finset.compl_empty]
        · rw [expand_theory, huniv _ h', Finset.inter_univ]
      · intro φ h
        dsimp only at h
        split_ifs at h with h'
        · rw [provable_iff, neg_fst, h', Finset.compl_empty]
        · exact absurd (h 0 fun ψ hψ => hψ (Finset.mem_univ 0)) (Finset.notMem_empty _)
      · intro φ ψ h
        dsimp only
        rw [equivalent_iff_fst.mp h]
      · intro φ ψ χ hχ
        by_cases h : φ.1 = ∅
        · intro w hw
          have : w ∈ φ.1 := hw φ (.inr (by simp [h]))
          exact absurd (h ▸ this) (Finset.notMem_empty w)
        by_cases h' : ψ.1 = ∅
        · intro w hw
          exact absurd (h' ▸ hw ψ (Set.mem_insert ψ _)) (Finset.notMem_empty w)
        · have hand : (conj false (fun _ _ => false) φ ψ).1 ≠ ∅ := by
            simp [conj, huniv _ h, huniv _ h']
          dsimp only at hχ ⊢
          rw [and_eq, ite_eq_right hand] at hχ
          rw [ite_eq_right h]
          exact subset_expand hχ
      · intro φ ψ hn
        dsimp only at hn ⊢
        split_ifs at hn ⊢ with h h' h'
        · exact absurd (.inl rfl) hn
        · exact absurd (.inl rfl) hn
        · refine absurd (?_ : Finset.univ ⊆ ((logic false fun _ _ => false).neg ψ).1) hn
          rw [and_eq] at h'
          simp only [conj, huniv _ h, Finset.univ_inter] at h'
          rw [neg_fst, h', Finset.compl_empty]
        · rw [expand_theory]
          rw [and_eq] at h'
          simp only [conj, huniv _ h, Finset.univ_inter] at h'
          rw [huniv _ h', Finset.inter_univ]
  · obtain ⟨n, T, t, tag, k, R, h, h'⟩ := revision_examples i hi
    exact ⟨_, logic t tag, theory k, fun φ => theory (R φ), compact_logic, isTheory_theory,
      fun hn => h ((revisionCheck_iff i).mpr hn),
      fun j hj => (revisionCheck_iff j).mp (h' j hj)⟩

end BeliefRevision
