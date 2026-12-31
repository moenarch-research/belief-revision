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

/-- The defined connectives of propositional logic have their truth tables. -/
example (v : ℕ → Bool) (φ ψ : Formula ℕ) :
    ((classical ℕ).or φ ψ).eval v = (φ.eval v || ψ.eval v) ∧
    ((classical ℕ).and φ ψ).eval v = (φ.eval v && ψ.eval v) ∧
    (classical ℕ).top.eval v = true ∧ (classical ℕ).bot.eval v = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Logic.or, Logic.and, Logic.top, Logic.neg, classical,
    ofSat, eval] <;> cases φ.eval v <;> cases ψ.eval v <;> rfl

/-- `p ∧ q` is equivalent to `q ∧ p`, and not to `p`, although it implies `p`. -/
example : let L := classical ℕ
    L.Equivalent (L.and (.atom 0) (.atom 1)) (L.and (.atom 1) (.atom 0)) ∧
    ¬ L.Equivalent (L.and (.atom 0) (.atom 1)) (.atom 0) ∧
    L.Provable (L.imp (L.and (.atom 0) (.atom 1)) (.atom 0)) := by
  refine ⟨⟨fun v _ => ?_, fun v _ => ?_⟩, fun h => ?_, fun v _ => ?_⟩
  · cases h₀ : v 0 <;> cases h₁ : v 1 <;> simp [Logic.and, Logic.neg, classical, ofSat, eval, *]
  · cases h₀ : v 0 <;> cases h₁ : v 1 <;> simp [Logic.and, Logic.neg, classical, ofSat, eval, *]
  · have := h.2 (fun n => n == 0) (by simp)
    simp [Logic.and, Logic.neg, classical, ofSat, eval] at this
  · cases h₀ : v 0 <;> cases h₁ : v 1 <;> simp [Logic.and, Logic.neg, classical, ofSat, eval, *]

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

/-- The world `w`, as the set of the formulas that are true in it. -/
def world (w : Fin 3) : L₃.World := ⟨{φ | w ∈ φ.1}, isWorld_ofSat w⟩

/-- There are no other worlds. -/
theorem exists_world (M : L₃.World) : ∃ w, M = world w := by
  obtain ⟨M, hM⟩ := M
  have hcl := isTheory_iff.mp hM.isTheory
  obtain ⟨w, hw⟩ : ∃ w : Fin 3, ({w}, ()) ∈ M := by
    by_contra! h
    refine hM.bot_notMem (hcl _ fun w hw => ?_)
    have : w ∈ (L₃.neg ({w}, ())).1 := hw _ ((hM.mem_or_neg_mem ({w}, ())).resolve_left (h w))
    rw [neg_fst] at this
    simp at this
  refine ⟨w, Subtype.ext (Set.ext fun φ => ⟨fun h => ?_, fun h => hcl φ fun v hv => ?_⟩)⟩
  · by_contra hn
    refine hM.bot_notMem (hcl _ fun v hv => ?_)
    exact absurd (Finset.mem_singleton.mp (hv _ hw) ▸ hv _ h) hn
  · exact Finset.mem_singleton.mp (hv _ hw) ▸ h

/-- The remainders of the last example but one are all that there are. -/
theorem remainders_zero :
    remainders L₃ (theory {0}) ({0}, ()) = {theory {0, 1}, theory {0, 2}} := by
  have hinter : ∀ w : Fin 3, theory (T := Unit) {0} ∩ (world w).1 = theory {0, w} := fun w =>
    Set.ext fun _ => ((Finset.insert_subset_iff.trans (and_comm.trans
      (and_congr_left' Finset.singleton_subset_iff))).trans
        (and_comm.trans (and_congr_left' Finset.singleton_subset_iff.symm))).symm
  ext X
  rw [mem_remainders_iff compact_logic isTheory_theory (Finset.Subset.refl {0})]
  constructor
  · rintro ⟨M, hM, hφ, rfl⟩
    obtain ⟨w, hw⟩ := exists_world ⟨M, hM⟩
    obtain rfl : M = (world w).1 := congrArg Subtype.val hw
    rw [hinter]
    have h0 : w ≠ 0 := fun h => hφ (Finset.mem_singleton.mpr h)
    have : ∀ w : Fin 3, w ≠ 0 → w = 1 ∨ w = 2 := by decide
    rcases this w h0 with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  · rintro (rfl | rfl)
    · exact ⟨_, (world 1).2, (by decide : (1 : Fin 3) ∉ ({0} : Finset _)), (hinter 1).symm⟩
    · exact ⟨_, (world 2).2, (by decide : (2 : Fin 3) ∉ ({0} : Finset _)), (hinter 2).symm⟩

theorem theory_ne : theory (T := Unit) ({0, 1} : Finset (Fin 3)) ≠ theory {0, 2} :=
  fun h => absurd (theory_inj.mp h) (by decide)

/-- If `R` prefers the remainder that belongs to the world `1`, then every selection function that
goes by `R` picks this one, and contraction gives it. -/
example {R : Set (Finset (Fin 3) × Unit) → Set (Finset (Fin 3) × Unit) → Prop} {γ}
    (hR : ∀ Y X, R Y X ↔ Y = X ∨ X = theory {0, 1}) (hγ : IsRelational L₃ (theory {0}) R γ) :
    γ (remainders L₃ (theory {0}) ({0}, ())) = {theory {0, 1}} ∧
    partialMeet L₃ (theory {0}) γ ({0}, ()) = theory {0, 1} := by
  have h : γ (remainders L₃ (theory {0}) ({0}, ())) = {theory {0, 1}} := by
    rw [hγ _ (remainders_zero ▸ ⟨_, .inl rfl⟩), remainders_zero]
    ext X
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, hR,
      Set.mem_ofPred_eq]
    refine ⟨fun h => ?_, fun h => ⟨.inl h, .inr h, .inr h⟩⟩
    exact h.2.1.elim Eq.symm id
  exact ⟨h, by rw [partialMeet, h, Set.sInter_singleton]⟩

/-- To select everything goes by the relation that always holds, and by no relation that prefers one
of two remainders. -/
example : IsRelational L₃ (theory {0}) (fun _ _ => True) (fun S => S) ∧
    ¬ IsRelational L₃ (theory {0}) (fun Y X => Y = X ∨ X = theory {0, 1}) (fun S => S) := by
  refine ⟨fun φ _ => by simp, fun h => ?_⟩
  have h2 : theory {0, 2} ∈ remainders L₃ (theory {0}) ({0}, ()) := remainders_zero ▸ .inr rfl
  have h1 : theory {0, 1} ∈ remainders L₃ (theory {0}) ({0}, ()) := remainders_zero ▸ .inl rfl
  have h2' := (h _ ⟨_, h2⟩).subset h2
  exact (h2'.2 _ h1).elim theory_ne fun h => theory_ne h.symm

/-- The selection function of a contraction that leads to `0` or `1` picks the remainder of `1`. If
there is nothing to pick from, it gives the belief set. -/
example : let c : Finset (Fin 3) × Unit → Set (Finset (Fin 3) × Unit) := fun φ =>
      theory (if 1 ∈ φ.1 then {0} else {0, 1})
    selectionOf L₃ (theory {0}) c (remainders L₃ (theory {0}) ({0}, ())) = {theory {0, 1}} ∧
    selectionOf L₃ (theory {0}) c ∅ = {theory {0}} := by
  intro c
  have hne : (remainders L₃ (theory {0}) ({0}, ())).Nonempty := remainders_zero ▸ ⟨_, .inl rfl⟩
  refine ⟨?_, by simp [selectionOf]⟩
  ext X
  rw [selectionOf, ite_eq_right hne.ne_empty]
  constructor
  · rintro ⟨hX, φ, hφ, hsub⟩
    rw [remainders_zero] at hX
    refine hX.resolve_right fun h2 => ?_
    rw [Set.mem_singleton_iff.mp h2] at hsub
    have h2 := theory_subset.mp hsub
    split_ifs at h2 with h1
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)
  · rintro rfl
    exact ⟨remainders_zero ▸ .inl rfl, _, rfl, theory_subset.mpr (by decide)⟩

/-- The relation on remainders that comes from an order on worlds, here one that prefers the worlds
in which `{0, 1}` is true. The remainder of `1` is then better than that of `2`, not conversely, and
the belief set itself is better than any other set. -/
example : let le : L₃.World → L₃.World → Prop := fun M N =>
      ({0, 1}, ()) ∈ N.1 → (({0, 1}, ()) : Finset (Fin 3) × Unit) ∈ M.1
    remainderLE L₃ (theory {0}) le (theory {0, 2}) (theory {0, 1}) ∧
    ¬ remainderLE L₃ (theory {0}) le (theory {0, 1}) (theory {0, 2}) ∧
    ∀ Y, remainderLE L₃ (theory {0}) le Y (theory {0}) := by
  intro le
  have hinter : ∀ w : Fin 3, theory {0, w} = theory (T := Unit) {0} ∩ (world w).1 := fun w => by
    ext φ
    change {0, w} ⊆ φ.1 ↔ {0} ⊆ φ.1 ∧ w ∈ φ.1
    simp [Finset.insert_subset_iff]
  have hK : ∀ w : Fin 3, w ≠ 0 → ¬ theory (T := Unit) {0} ⊆ (world w).1 := fun w hw h =>
    hw (Finset.mem_singleton.mp (h (a := ({0}, ())) (Finset.Subset.refl {0})))
  refine ⟨.inr ⟨world 1, world 2, hK 1 (by decide), hK 2 (by decide), hinter 1, hinter 2, fun _ =>
    (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset _))⟩, ?_, fun _ => .inl rfl⟩
  rintro (h | ⟨M, N, -, -, hM, hN, hle⟩)
  · exact absurd (theory_inj.mp h) (by decide)
  · have h1 : (({0, 1}, ()) : Finset (Fin 3) × Unit) ∈ theory {0} ∩ N.1 :=
      hN ▸ Finset.Subset.refl _
    have h2 : (({0, 1}, ()) : Finset (Fin 3) × Unit) ∈ theory {0, 2} := hM ▸ ⟨h1.1, hle h1.2⟩
    exact absurd (show ({0, 2} : Finset (Fin 3)) ⊆ {0, 1} from h2) (by decide)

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

/-- The closest elements: those in the smallest sphere that contains any. If there is no smallest
one, there may be no closest elements. -/
example : closest {{0}, {0, 1, 2}, Set.univ} {1, 2, 5} = ({1, 2} : Set ℕ) ∧
    closest {{0}, {0, 1, 2}, Set.univ} {0, 1, 5} = ({0} : Set ℕ) ∧
    closest {{0}, {0, 1, 2}, Set.univ} {5, 6} = ({5, 6} : Set ℕ) ∧
    closest (Set.range Set.Iic) Set.univ = (∅ : Set ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [closest_eq (s := {0, 1, 2}) (by simp) ⟨1, by simp⟩ (by simp)]
    ext n; simp; lia
  · rw [closest_eq (s := {0}) (by simp) ⟨0, by simp⟩ (by simp)]
    ext n; simp
  · have h : ({0, 1, 2} ∩ {5, 6} : Set ℕ) = ∅ := by ext n; simp; lia
    rw [closest_eq (s := .univ) (by simp) ⟨5, by simp⟩ (by simp [h])]
    ext n; simp
  · refine Set.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
    have : a ≤ a - 1 := ha.2 _ ⟨a - 1, rfl⟩ ⟨a - 1, by simp⟩
    lia

/-- A sphere system: the worlds of a formula, and all worlds. -/
example : IsSphereSystem L₃ {L₃.worldsOf ({0}, ()), Set.univ} (L₃.worldsOf ({0}, ())) where
  chain := by simp
  centre_mem := .inl rfl
  centre_subset := by simp
  univ_mem := .inr rfl
  limit φ h := by
    by_cases h0 : (L₃.worldsOf ({0}, ()) ∩ L₃.worldsOf φ).Nonempty
    · exact ⟨_, .inl rfl, h0, by simp⟩
    · exact ⟨_, .inr rfl, by simpa using h, by simp [h0]⟩

/-- First `0`, then `1` and `2`. Revision by the most plausible worlds. -/
def bestRank (φ : Finset (Fin 3) × Unit) : Finset (Fin 3) :=
  φ.1.filter fun a => ∀ b ∈ φ.1, (![0, 1, 1] : Fin 3 → ℕ) a ≤ ![0, 1, 1] b

theorem isRevision_bestRank : IsRevision L₃ (theory {0}) fun φ => theory (bestRank φ) :=
  isRevision_iff_forall.mpr fun i => (revisionCheck_iff i).mp (by revert i; decide +kernel)

/-- The plausibility order of a revision function gives back the ranking from which the function was
made. -/
example (a b : Fin 3) : isRevision_bestRank.order (world a) (world b) ↔
    (![0, 1, 1] : Fin 3 → ℕ) a ≤ ![0, 1, 1] b := by
  have hle := isRevision_bestRank.isTotalPreorder_order compact_logic
  have key : ∀ (φ : Finset (Fin 3) × Unit) (c : Fin 3),
      world c ∈ minimals isRevision_bestRank.order (L₃.worldsOf φ) ↔ c ∈ bestRank φ := fun φ c => by
    rw [isRevision_bestRank.minimals_order compact_logic]
    exact ⟨fun h => h (a := (bestRank φ, ())) (Finset.Subset.refl _), fun h ψ hψ => hψ h⟩
  have hab : ∀ a b : Fin 3, world a ∈ L₃.worldsOf ({a, b}, ()) ∧
      world b ∈ L₃.worldsOf ({a, b}, ()) := fun a b =>
    ⟨show a ∈ ({a, b} : Finset (Fin 3)) by simp, show b ∈ ({a, b} : Finset (Fin 3)) by simp⟩
  have hbest : ∀ a b : Fin 3, a ∈ bestRank ({a, b}, ()) ↔
      (![0, 1, 1] : Fin 3 → ℕ) a ≤ ![0, 1, 1] b := by decide
  constructor
  · intro h
    rw [← hbest, ← key, hle.mem_minimals]
    refine ⟨(hab a b).1, fun w hw => ?_⟩
    obtain ⟨c, rfl⟩ := exists_world w
    rcases Finset.mem_insert.mp (show c ∈ ({a, b} : Finset _) from hw) with rfl | hc
    · exact hle.refl _
    · exact Finset.mem_singleton.mp hc ▸ h
  · intro h
    exact ((hle.mem_minimals.mp ((key _ a).mpr ((hbest a b).mpr h))).2 _ (hab a b).2)

/-! ### The Levi and the Harper identity -/

section Basic

/-- Four worlds. -/
abbrev L₄ : Logic (Finset (Fin 4) × Unit) := Tagged.logic () fun _ _ => ()

/-- `1` is preferred to `2` only if there is no other choice. -/
def oddRevise (φ : Finset (Fin 4) × Unit) : Finset (Fin 4) :=
  if 0 ∈ φ.1 then {0} else if φ.1 = {1, 2} then {1} else φ.1

/-- To give up `φ`, add the worlds that revision by `¬φ` would give. -/
def oddContract (φ : Finset (Fin 4) × Unit) : Finset (Fin 4) :=
  if 0 ∈ φ.1 then insert 0 (oddRevise (φ.1ᶜ, ())) else {0}

/-- These functions satisfy the basic postulates and not all eight. So the correspondence for the
basic postulates covers more than the one for all. -/
theorem odd_postulates : IsBasicRevision L₄ (theory {0}) (fun φ => theory (oddRevise φ)) ∧
    IsBasicContraction L₄ (theory {0}) (fun φ => theory (oddContract φ)) ∧
    ¬ IsRevision L₄ (theory {0}) (fun φ => theory (oddRevise φ)) ∧
    ¬ IsContraction L₄ (theory {0}) (fun φ => theory (oddContract φ)) := by
  have hr : ∀ i : Fin 8, i < 6 →
      revisionPostulate L₄ (theory {0}) (fun φ => theory (oddRevise φ)) i :=
    fun i hi => (revisionCheck_iff i).mp (by revert i; decide +kernel)
  have hc : ∀ i : Fin 8, i < 6 →
      contractionPostulate L₄ (theory {0}) (fun φ => theory (oddContract φ)) i :=
    fun i hi => (contractionCheck_iff i).mp (by revert i; decide +kernel)
  refine ⟨⟨hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
    hr 4 (by decide), hr 5 (by decide)⟩, ⟨hc 0 (by decide), hc 1 (by decide), hc 2 (by decide),
    hc 3 (by decide), hc 4 (by decide), hc 5 (by decide)⟩, fun h => ?_, fun h => ?_⟩
  · have h : ∀ i, RevisionCheck () (fun _ _ => ()) {0} oddRevise i := fun i =>
      (revisionCheck_iff i).mpr (isRevision_iff_forall.mp h i)
    exact absurd h (by decide +kernel)
  · have h : ∀ i, ContractionCheck () (fun _ _ => ()) {0} oddContract i := fun i =>
      (contractionCheck_iff i).mpr (isContraction_iff_forall.mp h i)
    exact absurd h (by decide +kernel)

/-- The two identities turn them into each other. -/
example : levi L₄ (fun φ => theory (oddContract φ)) = (fun φ => theory (oddRevise φ)) ∧
    harper L₄ (theory {0}) (fun φ => theory (oddRevise φ)) = (fun φ => theory (oddContract φ)) := by
  have hl : levi L₄ (fun φ => theory (oddContract φ)) = (fun φ => theory (oddRevise φ)) := by
    funext φ
    have key : ∀ φ : Finset (Fin 4) × Unit, oddContract (φ.1ᶜ, ()) ∩ φ.1 = oddRevise φ := by
      decide +kernel
    have hneg : L₄.neg φ = (φ.1ᶜ, ()) := Prod.ext neg_fst rfl
    rw [levi, expand_theory, hneg, key]
  exact ⟨hl, by rw [← hl, odd_postulates.2.1.harper_levi]⟩

/-- The same as a statement on the correspondence, in both directions. -/
example :
    let e := basicContractionEquivBasicRevision (L := L₄) (K := theory {0}) isTheory_theory
    (e ⟨_, odd_postulates.2.1⟩).1 ({1, 2}, ()) = theory {1} ∧
    (e ⟨_, odd_postulates.2.1⟩).1 ({1, 2, 3}, ()) = theory {1, 2, 3} ∧
    (e.symm ⟨_, odd_postulates.1⟩).1 ({0, 3}, ()) = theory {0, 1} ∧
    (e.symm ⟨_, odd_postulates.1⟩).1 ({1, 2}, ()) = theory {0} := by
  have hneg : ∀ φ, L₄.neg φ = (φ.1ᶜ, ()) := fun φ => Prod.ext neg_fst rfl
  have hinter : ∀ R S : Finset (Fin 4), theory (T := Unit) R ∩ theory S = theory (R ∪ S) :=
    fun R S => Set.ext fun _ => Finset.union_subset_iff.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change L₄.expand (theory (oddContract (L₄.neg ({1, 2}, ())))) ({1, 2}, ()) = _
    rw [expand_theory, hneg]; congr 1
  · change L₄.expand (theory (oddContract (L₄.neg ({1, 2, 3}, ())))) ({1, 2, 3}, ()) = _
    rw [expand_theory, hneg]; congr 1
  · change theory {0} ∩ theory (oddRevise (L₄.neg ({0, 3}, ()))) = _
    rw [hinter, hneg]; congr 1
  · change theory {0} ∩ theory (oddRevise (L₄.neg ({1, 2}, ()))) = _
    rw [hinter, hneg]; congr 1

end Basic

/-- The tag of a conjunction in the counterexample to extensionality: it is that of the first
member if this is `{0}` or the second is a tautology, and otherwise that of the second. -/
example : ∀ φ ψ : Finset (Fin 3) × Bool, (logic false pickTag).and φ ψ =
    (φ.1 ∩ ψ.1, if φ.1 = {0} ∨ ψ.1 = .univ then φ.2 else ψ.2) := by
  simp only [and_eq]
  decide +kernel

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

/-- The best worlds in `A` come first, and all others are turned around. -/
def turn (e : State (Fin 3)) (A : Set (Fin 3)) : State (Fin 3) where
  bel := minimals e.le A
  le a b := a ∈ minimals e.le A ∨ (b ∉ minimals e.le A ∧ e.le b a)
  isTotalPreorder.total a b := by have := e.isTotalPreorder.total a b; tauto
  isTotalPreorder.trans {a b c} h₁ h₂ := by
    have := e.isTotalPreorder.trans (a := c) (b := b) (c := a)
    tauto
  faithful a ha b := ⟨.inl ha, fun hb h => h.elim hb fun h => h.1 ha⟩

/-- (C1) does not follow from the basic postulates, and natural revision satisfies it. If
`0 < 1 < 2` and nothing new is learned, `turn` puts `2` before `1`. Then `{1, 2}` leads to `2`
instead of `1`. -/
example : IsStateRevision State.bel turn ∧ ¬ DP1 State.bel turn ∧
    DP1 State.bel (State.natural (W := Fin 3)) := by
  have hr : Represents State.bel turn State.le :=
    ⟨State.isTotalPreorder, State.faithful, fun _ _ => rfl⟩
  refine ⟨isStateRevision_iff.mpr ⟨_, hr⟩, fun h => ?_, State.natural_darwichePearl.2.1⟩
  have h₁ : (ranked ![0, 1, 2] (by decide)).le 1 2 := by change 1 ≤ 2; decide
  rcases ((dp1_iff hr).mp h _ Set.univ 1 trivial 2 trivial).mpr h₁ with h | ⟨-, h⟩
  · exact absurd (h.2 0 trivial (by change 0 ≤ 1; decide)) (by change ¬ (1 ≤ 0); decide)
  · exact absurd h (by change ¬ (2 ≤ 1); decide)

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
