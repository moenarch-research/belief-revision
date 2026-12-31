/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefRevision

/-! Worked examples from the literature on belief change. -/

namespace BeliefRevisionTest.Examples

open BeliefRevision BeliefRevision.Logic BeliefRevision.Formula

/-! ### Recovery: Cleopatra's child

You believe that Cleopatra had a son, and so that she had a child. You learn that the source is
unreliable and give up the belief in a child, and with it the belief in a son. Then you learn from
elsewhere that she did have a child. Recovery makes you believe again that she had a son. The
example is Hansson's, who has a son and a daughter; here there is only the son. The logic is that of
the valuations in which a son is a child. -/

/-- The two atoms. -/
inductive Family
  | son | child
  deriving DecidableEq

/-- Propositional logic in which "she had a son" implies "she had a child" by the meaning of the
words. -/
def familyLogic : Logic (Formula Family) :=
  .ofSat (fun (v : {v : Family → Bool // v .son = true → v .child = true}) φ => φ.eval v.1 = true)
    .bot .imp (by simp [eval]) (by simp [eval, imp_iff_not_or])

/-- She had a son. -/
def son : Formula Family := .atom .son

/-- She had a child. -/
def child : Formula Family := .atom .child

/-- The initial beliefs: that she had a son, and what follows. -/
def cleopatra : Set (Formula Family) := familyLogic.Cn {son}

theorem provable_son_child : familyLogic.Provable (son.imp child) := fun v _ => by
  have := v.2
  simpa [eval, son, child, imp_iff_not_or] using this

theorem son_mem : son ∈ cleopatra := subset_Cn rfl

theorem child_mem : child ∈ cleopatra := isTheory_Cn.mp (provable_son_child.mem isTheory_Cn) son_mem

/-- With the belief in a child goes the belief in a son. -/
example {c : Formula Family → Set (Formula Family)}
    (hc : IsBasicContraction familyLogic cleopatra c) : son ∉ c child := fun h => by
  refine hc.success child (fun hp => ?_)
    ((hc.closure child).mp (provable_son_child.mem (hc.closure child)) h)
  exact absurd (hp ⟨fun _ => false, by simp⟩ (by simp)) (by simp [child, eval])

/-- With the belief in a child comes the belief in a son. -/
example {c : Formula Family → Set (Formula Family)}
    (hc : IsBasicContraction familyLogic cleopatra c) : son ∈ familyLogic.expand (c child) child :=
  hc.recovery child son_mem

/-! ### Two suspects

The butler did it or the gardener did it, and you believe that it was the butler. Worlds: `0` for
the butler alone, `1` for the gardener alone, `2` for both, `3` for neither. -/

section Suspects

open Tagged

/-- The language of the sets of the four worlds. -/
abbrev Prop4 : Type := Finset (Fin 4) × Unit

/-- Its logic. -/
abbrev logic4 : Logic Prop4 := Tagged.logic () fun _ _ => ()

/-- Plausibility: first the butler alone, then the gardener alone, then both or neither. -/
def rank : Fin 4 → ℕ := ![0, 1, 2, 2]

/-- Revision by the most plausible worlds. -/
def revise (φ : Prop4) : Finset (Fin 4) := φ.1.filter fun a => ∀ b ∈ φ.1, rank a ≤ rank b

/-- It has all eight postulates. -/
theorem isRevision_revise : IsRevision logic4 (theory {0}) fun φ => theory (revise φ) :=
  isRevision_iff_forall.mpr fun i => (revisionCheck_iff i).mp (by revert i; decide +kernel)

/-- If you learn that it was not the butler, you believe that it was the gardener. -/
example : (({1, 2}, ()) : Prop4) ∈ theory (T := Unit) (revise (({0, 2} : Finset (Fin 4))ᶜ, ())) :=
  show revise (({0, 2} : Finset (Fin 4))ᶜ, ()) ⊆ {1, 2} by decide

/-- The Harper identity gives a contraction. If you stop believing that it was the butler, you still
believe that it was one of the two, and not both. -/
example : IsContraction logic4 (theory {0}) (harper logic4 (theory {0}) fun φ =>
      theory (revise φ)) ∧
    ((({0, 2}, ()) : Prop4) ∉ harper logic4 (theory {0}) (fun φ => theory (revise φ))
      ({0, 2}, ())) ∧
    ((({0, 1}, ()) : Prop4) ∈ harper logic4 (theory {0}) (fun φ => theory (revise φ))
      ({0, 2}, ())) := by
  refine ⟨isRevision_revise.isContraction_harper isTheory_theory, fun h => ?_, ?_, ?_⟩
  · have : revise (logic4.neg ({0, 2}, ())) ⊆ {0, 2} := h.2
    revert this
    decide
  · exact (by decide : ({0} : Finset (Fin 4)) ⊆ {0, 1})
  · exact (by decide : revise (logic4.neg ({0, 2}, ())) ⊆ {0, 1})

/-- A set of beliefs that contains "the butler" cannot be revised in this way by a contradiction
without becoming inconsistent. -/
example : logic4.bot ∈ theory (T := Unit) (revise (∅, ())) := Finset.empty_subset _

/-- Full meet contraction by `φ` leaves only consequences of `¬φ`, so that you no longer believe
that it was one of the two. -/
example : (({0, 1, 2}, ()) : Prop4) ∉
    partialMeet logic4 (theory {0}) (fun S => S) ({0, 2}, ()) := by
  rw [fullMeet_eq compact_logic isTheory_theory (by decide : ({0} : Finset (Fin 4)) ⊆ {0, 2})
    fun h => absurd (provable_iff.mp h) (by decide)]
  intro h
  exact absurd (h.2 (3 : Fin 4) (by rintro _ rfl; decide)) (by decide)

end Suspects

/-! ### Dalal's operator

The distance between two valuations is the number of atoms at which they differ. To revise `ψ` by
`μ`, take the valuations of `μ` that are closest to one of `ψ`. -/

section Dalal

variable {α : Type} [Fintype α]

/-- The number of atoms at which two valuations differ. -/
def dist (v w : α → Bool) : ℕ := (Finset.univ.filter fun a => v a ≠ w a).card

/-- `v` is at least as close to `S` as `w`. -/
def closer (S : Set (α → Bool)) (v w : α → Bool) : Prop := ∀ m ∈ S, ∃ m' ∈ S, dist m' v ≤ dist m w

theorem isTotalPreorder_closer (S : Set (α → Bool)) : IsTotalPreorder (closer S) where
  total v w := by
    by_contra! h
    simp only [closer, not_forall, not_exists, not_and, not_le] at h
    obtain ⟨⟨m, hm, h₁⟩, m', hm', h₂⟩ := h
    exact absurd ((h₁ m' hm').trans (h₂ m hm)) (lt_irrefl _)
  trans h₁ h₂ m hm := by
    obtain ⟨m', hm', h⟩ := h₂ m hm
    obtain ⟨m'', hm'', h'⟩ := h₁ m' hm'
    exact ⟨m'', hm'', h'.trans h⟩

theorem faithful_closer (S : Set (α → Bool)) : Faithful S (closer S) := by
  have h0 : ∀ v : α → Bool, dist v v = 0 := by simp [dist]
  refine fun v hv w => ⟨fun m _ => ⟨v, hv, by simp [h0]⟩, fun hw h => ?_⟩
  obtain ⟨m, hm, hle⟩ := h v hv
  rw [h0, Nat.le_zero, dist, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hle
  obtain rfl : m = w := funext fun a => by simpa using hle (Finset.mem_univ a)
  exact hw hm

/-- There is an operator with (R1)–(R6) that revises in this way. -/
theorem exists_dalal : ∃ rev : Formula α → Formula α → Formula α, IsKMRevision rev ∧
    ∀ ψ μ, (rev ψ μ).models = minimals (closer ψ.models) μ.models :=
  exists_isKMRevision (fun ψ => isTotalPreorder_closer ψ.models) (fun ψ => faithful_closer ψ.models)
    fun _ _ h => by rw [h]

/-- `p ∧ q`, revised by `¬p`, is `¬p ∧ q`. -/
example {rev : Formula (Fin 2) → Formula (Fin 2) → Formula (Fin 2)}
    (h : ∀ ψ μ, (rev ψ μ).models = minimals (closer ψ.models) μ.models) :
    let L := classical (Fin 2)
    let p := atom (0 : Fin 2)
    let q := atom (1 : Fin 2)
    (rev (L.and p q) (L.neg p)).models = (L.and (L.neg p) q).models := by
  intro L p q
  have hψ : (L.and p q).models = {![true, true]} := by
    rw [models_and]; ext v; simp [p, q, models, eval, funext_iff, Fin.forall_fin_two]
  have hμ : (L.neg p).models = {v | v 0 = false} := by
    rw [models_neg]; ext v; simp [p, models, eval]
  have hr : (L.and (L.neg p) q).models = {v | v 0 = false ∧ v 1 = true} := by
    rw [models_and, hμ]; ext v; simp [q, models, eval]
  rw [h, hψ, hμ, hr]
  ext v
  rw [(isTotalPreorder_closer _).mem_minimals]
  simp only [closer, Set.mem_singleton_iff, forall_eq, exists_eq_left, Set.mem_ofPred_eq]
  revert v
  decide

end Dalal

/-! ### Iterated revision: the red bird

You see a strange animal. At first you think that it is a bird (world `0`). Worlds `1` and `2` are a
red and a brown animal that is no bird, `1` being more plausible. -/

section Iterated

/-- The state given by a ranking of three worlds. -/
def ofRank (r : Fin 3 → ℕ) : State (Fin 3) where
  bel := minimals (fun a b => r a ≤ r b) Set.univ
  le a b := r a ≤ r b
  isTotalPreorder := ⟨fun a b => le_total (r a) (r b), fun h h' => h.trans h'⟩
  faithful := by
    have h : IsTotalPreorder fun a b => r a ≤ r b := ⟨fun a b => le_total (r a) (r b), le_trans⟩
    rcases (minimals (fun a b => r a ≤ r b) Set.univ).eq_empty_or_nonempty with he | hne
    · rw [he]; exact fun a ha => absurd ha (Set.notMem_empty a)
    · exact (h.faithful_iff hne).mpr rfl

/-- First `0`, then `1`, then `2`. -/
def start : State (Fin 3) := ofRank ![0, 1, 2]

/-- First you learn that it is no bird: `{1, 2}`. Then you learn that the first or the last world is
actual: `{0, 2}`. With natural revision the first information is forgotten. -/
example : ((start.natural {1, 2}).natural {0, 2}).bel = {0} := by
  ext a
  simp only [State.natural, minimals, start, ofRank, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert a
  decide

/-- With lexicographic revision it is kept. -/
example : ((start.lexicographic {1, 2}).lexicographic {0, 2}).bel = {2} := by
  ext a
  refine (State.isTotalPreorder _).mem_minimals.trans ?_
  simp only [State.lexicographic, start, ofRank, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a
  decide

end Iterated

end BeliefRevisionTest.Examples
