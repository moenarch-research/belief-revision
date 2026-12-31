/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefRevision

/-! Sanity checks: the definitions have instances and non-instances, and the hypotheses of the main
theorems can be met. -/

namespace BeliefRevisionTest.Sanity

open BeliefRevision BeliefRevision.Logic BeliefRevision.Formula BeliefRevision.Tagged

/-! ### The logic -/

/-- Three worlds; formulas are sets of worlds. -/
abbrev L₃ : Logic (Finset (Fin 3) × Unit) := Tagged.logic () fun _ _ => ()

/-- Classical logic proves `p → p` and not `p`. -/
example : (classical ℕ).Provable (.imp (.atom 0) (.atom 0)) ∧
    ¬ (classical ℕ).Provable (.atom 0) :=
  ⟨fun v _ => by simp [eval], fun h => absurd (h (fun _ => false) (by simp)) (by simp [eval])⟩

/-- A single atom is no belief set; what follows from it is one. -/
example : (classical ℕ).IsTheory ((classical ℕ).Cn {.atom 0}) ∧
    ¬ (classical ℕ).IsTheory {.atom 0} := by
  refine ⟨isTheory_Cn, fun h => ?_⟩
  have := isTheory_iff.mp h (.imp .bot .bot) fun v _ => by simp [eval]
  simp at this

/-- Peirce's law holds in every compact logic, because it is a tautology. -/
example {F : Type} {L : Logic F} (hL : L.Compact) (φ ψ : F) :
    L.Provable (L.imp (L.imp (L.imp φ ψ) φ) φ) := by
  have h : (((Formula.atom true).imp (.atom false)).imp (.atom true)).imp (.atom true) ∈
      (classical Bool).Cn ∅ := fun v _ => by cases hv : v true <;> simp [eval, hv]
  simpa [toLogic, Provable] using hL.supraclassical (fun b => if b then φ else ψ) h

/-- The formulas that are true in a valuation form a world; the tautologies do not. -/
example : (classical ℕ).IsWorld {φ | φ.eval (fun _ => true) = true} ∧
    ¬ (classical ℕ).IsWorld ((classical ℕ).Cn ∅) := by
  refine ⟨isWorld_ofSat _, fun h => ?_⟩
  rcases h.mem_or_neg_mem (.atom 0) with h | h
  · exact absurd (h (fun _ => false) (by simp)) (by simp [eval])
  · exact absurd (h (fun _ => true) (by simp)) (by simp [eval, Logic.neg, classical, ofSat])

/-- The logic of all sets of natural numbers. -/
def infinitary : Logic (Set ℕ) :=
  .ofSat (fun n A => n ∈ A) ∅ (fun A B => Aᶜ ∪ B) (by simp) (by simp [imp_iff_not_or])

/-- It is not compact: "there are at least `n`", for all `n` together, is inconsistent, but no
finite part of it is. So compactness does not follow from the axioms of a logic. -/
example : ¬ infinitary.Compact := by
  intro h
  obtain ⟨Y, hY, hfin, hbot⟩ := h (Set.range fun n => {m | n ≤ m}) ∅ fun w hw =>
    absurd (hw _ ⟨w + 1, rfl⟩) (by simp)
  have : ∃ N, ∀ A ∈ Y, N ∈ A := by
    clear hbot
    induction Y, hfin using Set.Finite.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert A Y _ _ ih =>
      obtain ⟨N, hN⟩ := ih ((Set.subset_insert A Y).trans hY)
      obtain ⟨n, rfl⟩ := hY (Set.mem_insert A Y)
      refine ⟨max n N, ?_⟩
      rintro B (rfl | hB)
      · exact le_max_left n N
      · obtain ⟨k, rfl⟩ := hY (Set.mem_insert_of_mem _ hB)
        exact (show k ≤ N from hN _ hB).trans (le_max_right n N)
  obtain ⟨N, hN⟩ := this
  exact hbot N hN

/-! ### Contraction without recovery -/

/-- Giving up `φ` by falling back to the tautologies satisfies all postulates but recovery. -/
example : ¬ IsBasicContraction L₃ (theory {0}) fun φ =>
    theory (if 0 ∈ φ.1 ∧ φ.1 ≠ .univ then .univ else {0}) := by
  intro h
  have := (contractionCheck_iff (tag := fun _ _ => ()) 4).mpr h.recovery
  revert this
  decide

/-! ### Remainders -/

/-- If the belief set is that of world `0`, giving up the strongest belief leaves two remainders,
one for each of the other worlds. -/
example : theory {0, 1} ∈ remainders L₃ (theory {0}) ({0}, ()) ∧
    theory {0, 2} ∈ remainders L₃ (theory {0}) ({0}, ()) ∧
    theory .univ ∉ remainders L₃ (theory {0}) ({0}, ()) := by
  have hworld : ∀ w : Fin 3, L₃.IsWorld (theory {w}) := fun w => by
    have h : L₃.IsWorld {φ | w ∈ φ.1} := isWorld_ofSat w
    have : theory (T := Unit) {w} = {φ | w ∈ φ.1} := Set.ext fun _ => Finset.singleton_subset_iff
    rwa [this]
  have hinter : ∀ w : Fin 3, theory (T := Unit) {0} ∩ theory {w} = theory {0, w} := fun w =>
    Set.ext fun _ => (Finset.insert_subset_iff.trans
      (and_congr_left fun _ => Finset.singleton_subset_iff.symm)).symm
  have key : ∀ w : Fin 3, w ≠ 0 → theory {0, w} ∈ remainders L₃ (theory {0}) ({0}, ()) :=
    fun w hw => (mem_remainders_iff compact_logic isTheory_theory
      (Finset.Subset.refl {0})).mpr ⟨_, hworld w, fun h =>
        hw (Finset.mem_singleton.mp (h (Finset.mem_singleton_self w))), (hinter w).symm⟩
  refine ⟨key 1 (by decide), key 2 (by decide), fun h => ?_⟩
  -- the tautologies alone are not maximal
  have h₁ := maximal_of_mem_remainders h
  have := h₁.le_of_ge (maximal_of_mem_remainders (key 1 (by decide))).prop
    (theory_subset.mpr (Finset.subset_univ _))
  exact absurd (theory_subset.mp this) (by decide)

/-- Selecting everything is a selection function. -/
example {F : Type} {L : Logic F} {K : Set F} :
    IsSelection L K fun S => {X | X ∈ S ∨ S = ∅ ∧ X = K} where
  subset φ h X hX := hX.resolve_right fun hn => h.ne_empty hn.1
  nonempty φ h := h.mono fun _ => .inl
  empty := by ext; simp

/-! ### Orders -/

/-- A faithful and an unfaithful order for the same set. -/
example : Faithful {n : ℕ | n = 0} (· ≤ ·) ∧ ¬ Faithful {n : ℕ | n = 1} (· ≤ ·) :=
  ⟨by rintro _ rfl b; exact ⟨Nat.zero_le b, fun hb h => hb (Nat.le_zero.mp h)⟩,
    fun h => absurd (h 1 rfl 0).1 (by decide)⟩

/-- The limit condition in Grove's theorem is not automatic: without a least element there is no
most plausible world. -/
example : minimals (fun a b : ℤ => a ≤ b) .univ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
  exact absurd (ha.2 (a - 1) trivial (by lia)) (by lia)

/-- The hypotheses of Grove's theorem can be met, with a revision function that is not trivial. -/
example : ∃ (K : Set (Finset (Fin 3) × Unit)) (r : Finset (Fin 3) × Unit → Set _), L₃.Compact ∧
    L₃.IsTheory K ∧ L₃.bot ∉ K ∧ IsRevision L₃ K r ∧ ∃ φ, L₃.bot ∉ r φ ∧ ¬ K ⊆ r φ := by
  refine ⟨theory {0}, fun φ => theory (if 0 ∈ φ.1 then {0} else φ.1), compact_logic,
    isTheory_theory, (by decide : ¬ ({0} : Finset (Fin 3)) ⊆ ∅), isRevision_iff_forall.mpr fun i =>
      (revisionCheck_iff i).mp (by revert i; decide +kernel), ({1}, ()), ?_, ?_⟩
  · exact (by decide : ¬ ({1} : Finset (Fin 3)) ⊆ ∅)
  · exact fun h => absurd (theory_subset.mp h) (by decide)

/-- A sphere system that is not one: two sets that are not nested. -/
example : ¬ ∃ k, IsSphereSystem L₃ {s | s = Set.univ ∨ s = L₃.worldsOf ({0}, ()) ∨
    s = L₃.worldsOf ({1}, ())} k := by
  rintro ⟨k, h⟩
  have hw : ∀ w : Fin 3, L₃.IsWorld {φ | w ∈ φ.1} := isWorld_ofSat
  rcases h.chain _ (.inr (.inl rfl)) _ (.inr (.inr rfl)) with h | h
  · exact absurd (h (a := ⟨_, hw 0⟩) (Finset.mem_singleton_self 0))
      (show (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) by decide)
  · exact absurd (h (a := ⟨_, hw 1⟩) (Finset.mem_singleton_self 1))
      (show (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) by decide)

/-! ### The Ramsey test

If the Ramsey test, `(K*4)`, `(K*5)` or the three formulas are left out of Gärdenfors's theorem, the
other hypotheses can be met. -/

theorem neg_notMem_iff (k : Finset (Fin 3)) (φ : Finset (Fin 3) × Unit) :
    L₃.neg φ ∉ theory (T := Unit) k ↔ (k ∩ φ.1).Nonempty := by
  change ¬ k ⊆ (L₃.neg φ).1 ↔ _
  rw [neg_fst, Finset.not_subset]
  simp [Finset.Nonempty]

/-- The family of all consistent belief sets. -/
def consistent : Set (Set (Finset (Fin 3) × Unit)) :=
  {K | ∃ k : Finset (Fin 3), k.Nonempty ∧ K = theory k}

/-- It is closed under expansion by compatible formulas, and has a member that is compatible with
three formulas that are pairwise inconsistent. -/
theorem consistent_spec : (∀ K ∈ consistent, L₃.IsTheory K) ∧
    (∀ K ∈ consistent, ∀ φ, L₃.neg φ ∉ K → L₃.expand K φ ∈ consistent) ∧
    ∃ K ∈ consistent, ∃ φ ψ χ, L₃.neg φ ∉ K ∧ L₃.neg ψ ∉ K ∧ L₃.neg χ ∉ K ∧
      L₃.Provable (L₃.neg (L₃.and φ ψ)) ∧ L₃.Provable (L₃.neg (L₃.and φ χ)) ∧
      L₃.Provable (L₃.neg (L₃.and ψ χ)) := by
  refine ⟨?_, ?_, theory .univ, ⟨_, Finset.univ_nonempty, rfl⟩, ({0}, ()), ({1}, ()), ({2}, ()),
    (neg_notMem_iff _ _).mpr (by decide), (neg_notMem_iff _ _).mpr (by decide),
    (neg_notMem_iff _ _).mpr (by decide), ?_, ?_, ?_⟩
  · rintro _ ⟨k, -, rfl⟩; exact isTheory_theory
  · rintro _ ⟨k, -, rfl⟩ φ h
    exact ⟨_, (neg_notMem_iff k φ).mp h, expand_theory⟩
  all_goals rw [provable_iff]; decide

/-- Without `(K*5)`: revision is expansion, and the conditional is material implication. The Ramsey
test is then the deduction theorem. This works in every logic. -/
example {F : Type} {L : Logic F} {S : Set (Set F)} (hS : ∀ K ∈ S, L.IsTheory K) :
    (∀ K ∈ S, ∀ φ ψ, L.imp φ ψ ∈ K ↔ ψ ∈ L.expand K φ) ∧
    (∀ K : Set F, ∀ φ, L.IsTheory (L.expand K φ)) ∧
    ∀ K : Set F, ∀ φ, L.neg φ ∉ K → L.expand K φ ⊆ L.expand K φ :=
  ⟨fun K hK _ _ => (hS K hK).imp_mem, fun _ _ => isTheory_expand, fun _ _ _ => subset_rfl⟩

/-- Without `(K*4)`: revision by `φ` forgets everything else, and the conditional is strict
implication, which is true everywhere or nowhere. -/
example : ∃
    (rev : Set (Finset (Fin 3) × Unit) → Finset (Fin 3) × Unit → Set (Finset (Fin 3) × Unit))
    (cond : Finset (Fin 3) × Unit → Finset (Fin 3) × Unit → Finset (Fin 3) × Unit),
    (∀ K ∈ consistent, ∀ φ ψ, cond φ ψ ∈ K ↔ ψ ∈ rev K φ) ∧
    (∀ K ∈ consistent, ∀ φ, L₃.IsTheory (rev K φ)) ∧
    ∀ K ∈ consistent, ∀ φ, L₃.bot ∈ rev K φ → L₃.Provable (L₃.neg φ) := by
  refine ⟨fun _ φ => theory φ.1, fun φ ψ => (if φ.1 ⊆ ψ.1 then .univ else ∅, ()), ?_,
    fun _ _ _ => isTheory_theory, fun _ _ φ h => ?_⟩
  · rintro _ ⟨k, hk, rfl⟩ φ ψ
    change k ⊆ (if φ.1 ⊆ ψ.1 then .univ else ∅) ↔ φ.1 ⊆ ψ.1
    split_ifs with h
    · exact iff_of_true (Finset.subset_univ k) h
    · exact iff_of_false (fun hn => hk.ne_empty (Finset.subset_empty.mp hn)) h
  · rw [provable_iff, neg_fst, Finset.subset_empty.mp (h : φ.1 ⊆ ∅), Finset.compl_empty]

/-- Without three formulas of this kind: the only belief set is that of world `0`. A conditional is
true if its conclusion holds after revision. -/
example : ∃ (rev : Finset (Fin 3) × Unit → Set (Finset (Fin 3) × Unit))
    (cond : Finset (Fin 3) × Unit → Finset (Fin 3) × Unit → Finset (Fin 3) × Unit),
    (∀ φ, L₃.neg φ ∉ theory {0} → L₃.expand (theory {0}) φ = theory {0}) ∧
    (∀ φ ψ, cond φ ψ ∈ theory (T := Unit) {0} ↔ ψ ∈ rev φ) ∧ IsRevision L₃ (theory {0}) rev := by
  refine ⟨fun φ => theory (if 0 ∈ φ.1 then {0} else φ.1),
    fun φ ψ => (if (if 0 ∈ φ.1 then {0} else φ.1) ⊆ ψ.1 then .univ else ∅, ()), fun φ h => ?_,
    fun φ ψ => ?_, isRevision_iff_forall.mpr fun i =>
      (revisionCheck_iff i).mp (by revert i; decide +kernel)⟩
  · have key : ∀ A : Finset (Fin 3), ({0} ∩ A).Nonempty → {0} ∩ A = {0} := by decide
    rw [expand_theory, key _ ((neg_notMem_iff _ φ).mp h)]
  · change {0} ⊆ (if (if 0 ∈ φ.1 then {0} else φ.1) ⊆ ψ.1 then Finset.univ else ∅) ↔
      (if 0 ∈ φ.1 then {0} else φ.1) ⊆ ψ.1
    split_ifs <;> simp_all

/-- Without the Ramsey test: revision by intersection if there is one. -/
example : ∃ (S : Set (Set (Finset (Fin 3) × Unit)))
    (rev : Set (Finset (Fin 3) × Unit) → Finset (Fin 3) × Unit → Set (Finset (Fin 3) × Unit)),
    (∀ K ∈ S, L₃.IsTheory K) ∧ (∀ K ∈ S, ∀ φ, L₃.neg φ ∉ K → L₃.expand K φ ∈ S) ∧
    (∀ K ∈ S, ∀ φ, L₃.IsTheory (rev K φ)) ∧
    (∀ K ∈ S, ∀ φ, L₃.neg φ ∉ K → L₃.expand K φ ⊆ rev K φ) ∧
    (∀ K ∈ S, ∀ φ, L₃.bot ∈ rev K φ → L₃.Provable (L₃.neg φ)) ∧
    ∃ K ∈ S, ∃ φ ψ χ, L₃.neg φ ∉ K ∧ L₃.neg ψ ∉ K ∧ L₃.neg χ ∉ K ∧
      L₃.Provable (L₃.neg (L₃.and φ ψ)) ∧ L₃.Provable (L₃.neg (L₃.and φ χ)) ∧
      L₃.Provable (L₃.neg (L₃.and ψ χ)) := by
  classical
  refine ⟨consistent, fun K φ => if L₃.neg φ ∈ K then theory φ.1 else L₃.expand K φ,
    consistent_spec.1, consistent_spec.2.1, ?_, ?_, ?_, consistent_spec.2.2⟩
  · intro K _ φ
    dsimp only
    split_ifs
    exacts [isTheory_theory, isTheory_expand]
  · intro K _ φ h
    exact (ite_eq_right h).symm.subset
  · rintro _ ⟨k, -, rfl⟩ φ h
    dsimp only at h
    split_ifs at h with h'
    · rw [provable_iff, neg_fst, Finset.subset_empty.mp h, Finset.compl_empty]
    · rw [expand_theory] at h
      exact absurd (Finset.subset_empty.mp h) ((neg_notMem_iff k φ).mp h').ne_empty

/-! ### Iterated revision -/

/-- Dropping the order after each revision satisfies the basic postulates, as in AGM, but not (C2).
The theorem `not_dp2_of_beliefSet` applies to it. -/
example : ∃ op : Set (Fin 3) → Set (Fin 3) → Set (Fin 3), IsStateRevision id op ∧ ¬ DP2 id op := by
  classical
  let op : Set (Fin 3) → Set (Fin 3) → Set (Fin 3) := fun k A =>
    if (k ∩ A).Nonempty then k ∩ A else A
  have h : IsStateRevision id op := by
    refine ⟨fun k A => ?_, fun k A h => ite_eq_left h, fun k A h => ?_, fun k A B => ?_,
      fun k A B h => ?_⟩
    · dsimp only [op, id]; split_ifs
      exacts [Set.inter_subset_right, subset_rfl]
    · dsimp only [op, id]; split_ifs with h'
      exacts [h', h]
    · dsimp only [op, id]
      split_ifs with h₁ h₂ h₂
      · rw [Set.inter_assoc]
      · rw [Set.inter_assoc]; exact Set.inter_subset_right
      · exact absurd (h₂.mono (Set.inter_subset_inter_right k Set.inter_subset_left)) h₁
      · exact subset_rfl
    · dsimp only [op, id] at h ⊢
      split_ifs at h ⊢ with h₁ h₂ h₂
      · rw [Set.inter_assoc]
      · exact absurd (h₁.mono (Set.inter_subset_inter_right k Set.inter_subset_left)) h₂
      · rw [Set.inter_assoc] at h; exact absurd h h₁
      · exact subset_rfl
  exact ⟨op, h, not_dp2_of_beliefSet h (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide)⟩

/-- After revision by `A` the most plausible worlds in `A` come first, and all other worlds are
equally plausible. -/
def flatten (e : State (Fin 3)) (A : Set (Fin 3)) : State (Fin 3) where
  bel := minimals e.le A
  le a b := a ∈ minimals e.le A ∨ b ∉ minimals e.le A
  isTotalPreorder := ⟨fun a b => by tauto, fun {a b c} h₁ h₂ => by tauto⟩
  faithful a ha b := ⟨.inl ha, fun hb h => h.elim hb fun h => h ha⟩

/-- Natural revision, but where a world in `A` and one outside `A` were equally plausible, the one
outside is now preferred, unless the other is among the best in `A`. -/
def against (e : State (Fin 3)) (A : Set (Fin 3)) : State (Fin 3) where
  bel := minimals e.le A
  le a b := a ∈ minimals e.le A ∨
    (b ∉ minimals e.le A ∧ e.le a b ∧ (e.le b a → a ∈ A → b ∈ A))
  isTotalPreorder.total a b := by have := e.isTotalPreorder.total a b; tauto
  isTotalPreorder.trans {a b c} h₁ h₂ := by
    have h := e.isTotalPreorder.trans (a := a) (b := b) (c := c)
    have h' := e.isTotalPreorder.trans (a := b) (b := c) (c := a)
    have h'' := e.isTotalPreorder.trans (a := c) (b := a) (c := b)
    tauto
  faithful a ha b := ⟨.inl ha, fun hb h => h.elim hb fun h => h.1 ha⟩

/-- A state in which `0` is best, and the ranks of `1` and `2` are as given. -/
def ranked (r : Fin 3 → ℕ) (h : ∀ a, r a = 0 ↔ a = 0) : State (Fin 3) where
  bel := {0}
  le a b := r a ≤ r b
  isTotalPreorder := ⟨fun a b => le_total (r a) (r b), le_trans⟩
  faithful := by
    rintro _ rfl b
    have h₀ : r 0 = 0 := (h 0).mpr rfl
    exact ⟨h₀.le.trans (Nat.zero_le _), fun hb (hle : r b ≤ r 0) =>
      hb ((h b).mp (Nat.le_zero.mp (hle.trans h₀.le)))⟩

/-- (C4) does not give (C3). In (CR3) the order is strict: with `0 < 1 < 2` and new information
`{0, 1}`, `flatten` makes `1` and `2` equally plausible. -/
example : IsStateRevision State.bel flatten ∧ DP4 State.bel flatten ∧
    ¬ DP3 State.bel flatten := by
  have hr : Represents State.bel flatten State.le :=
    ⟨State.isTotalPreorder, State.faithful, fun _ _ => rfl⟩
  refine ⟨isStateRevision_iff.mpr ⟨_, hr⟩, (dp4_iff hr).mpr fun e A a _ b hb _ =>
    .inr fun h => hb h.1, fun h => ?_⟩
  refine (dp3_iff hr).mp h (ranked ![0, 1, 2] (by decide)) {0, 1} 1 (.inr rfl) 2 (by simp)
    (by change ¬ (2 ≤ 1); decide) (.inr fun h => ?_)
  exact absurd (h.2 0 (.inl rfl) (by change 0 ≤ 1; decide)) (by change ¬ (1 ≤ 0); decide)

/-- (C3) does not give (C4). In (CR4) the order is weak: with `0 < 1 = 2` and new information
`{0, 1}`, `against` prefers `2` to `1`. -/
example : IsStateRevision State.bel against ∧ DP3 State.bel against ∧
    ¬ DP4 State.bel against := by
  have hr : Represents State.bel against State.le :=
    ⟨State.isTotalPreorder, State.faithful, fun _ _ => rfl⟩
  refine ⟨isStateRevision_iff.mpr ⟨_, hr⟩, (dp3_iff hr).mpr fun e A a _ b hb hlt h => ?_,
    fun h => ?_⟩
  · exact h.elim (fun h => hb h.1) fun h => hlt h.2.1
  · rcases (dp4_iff hr).mp h (ranked ![0, 1, 1] (by decide)) {0, 1} 1 (.inr rfl) 2 (by simp)
      (by change 1 ≤ 1; decide) with h | ⟨-, -, h⟩
    · exact absurd (h.2 0 (.inl rfl) (by change 0 ≤ 1; decide)) (by change ¬ (1 ≤ 0); decide)
    · exact absurd (h (by change 1 ≤ 1; decide) (.inr rfl)) (by simp)

/-- The two operators on orders differ from each other: only lexicographic revision by `{1, 2}`
moves `2` below `0`. -/
example (e : State (Fin 3)) (h : ∀ a b, e.le a b ↔ a ≤ b) :
    (e.lexicographic {1, 2}).le 2 0 ∧ ¬ (e.natural {1, 2}).le 2 0 := by
  constructor
  · exact .inl ⟨.inr rfl, by simp⟩
  · rintro (⟨-, h'⟩ | ⟨-, h'⟩)
    · exact absurd ((h 2 1).mp (h' 1 (.inl rfl) ((h 1 2).mpr (by decide)))) (by decide)
    · exact absurd ((h 2 0).mp h') (by decide)

end BeliefRevisionTest.Sanity
