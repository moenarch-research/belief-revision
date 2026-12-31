/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Order.Closure
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Data.Fintype.Powerset

/-!
# The underlying logic

Alchourrón, Gärdenfors and Makinson assume a language that is closed under the propositional
connectives, and a consequence operation `Cn` on it that is a closure operation, contains classical
tautological implication, satisfies the deduction theorem, and is compact.

`Logic F` is that notion for formulas of type `F`. The primitive connectives are `⊥` and `→`. The
others are defined from them in the usual classical way. Two axioms are enough: the deduction
theorem, in both directions, and double negation elimination. A compact logic then contains
classical consequence: `BeliefRevision.Logic.Compact.supraclassical`. Compactness is a separate
hypothesis, `Logic.Compact`, because only some results need it.

* `IsTheory`: a belief set, that is, a set closed under consequence.
* `IsWorld`: a maximal consistent theory.
* `Compact.exists_isWorld`: Lindenbaum's lemma.
* `Logic.ofSat`: the logic of a class of worlds with a satisfaction relation.
* `Formula.classical`: classical propositional logic. It is compact.

## References

* C. E. Alchourrón, P. Gärdenfors, D. Makinson, *On the logic of theory change: partial meet
  contraction and revision functions*, Journal of Symbolic Logic 50 (1985)
-/

@[expose] public section

namespace BeliefRevision

/-- A consequence operation on a language with `⊥` and `→` that has the deduction theorem and
classical negation. -/
structure Logic (F : Type*) where
  /-- The set of consequences of a set of formulas. -/
  Cn : ClosureOperator (Set F)
  /-- Falsity. -/
  bot : F
  /-- Material implication. -/
  imp : F → F → F
  /-- The deduction theorem and its converse, which is modus ponens. -/
  imp_mem_Cn' : ∀ {X : Set F} {φ ψ : F}, imp φ ψ ∈ Cn X ↔ ψ ∈ Cn (insert φ X)
  /-- Double negation elimination. -/
  mem_Cn_of_not_not' : ∀ {X : Set F} {φ : F}, imp (imp φ bot) bot ∈ Cn X → φ ∈ Cn X

namespace Logic

variable {F : Type*} (L : Logic F) {X Y K : Set F} {φ ψ χ : F}

/-- Negation, `φ → ⊥`. -/
def neg (φ : F) : F := L.imp φ L.bot

/-- Conjunction, `¬(φ → ¬ψ)`. -/
def and (φ ψ : F) : F := L.neg (L.imp φ (L.neg ψ))

/-- Disjunction, `¬φ → ψ`. -/
def or (φ ψ : F) : F := L.imp (L.neg φ) ψ

/-- Truth, `¬⊥`. -/
def top : F := L.neg L.bot

/-- A belief set, or theory: a set of formulas that contains all its consequences. -/
def IsTheory (K : Set F) : Prop := L.Cn.IsClosed K

/-- The formula `φ` is a theorem of the logic: a consequence of nothing. -/
def Provable (φ : F) : Prop := φ ∈ L.Cn ∅

/-- `φ` and `ψ` are logically equivalent. -/
def Equivalent (φ ψ : F) : Prop := L.Provable (L.imp φ ψ) ∧ L.Provable (L.imp ψ φ)

/-- Expansion `K + φ`: add `φ` and close under consequence. -/
def expand (K : Set F) (φ : F) : Set F := L.Cn (insert φ K)

/-- Every consequence of a set already follows from a finite part of it. -/
def Compact : Prop := ∀ X φ, φ ∈ L.Cn X → ∃ Y ⊆ X, Y.Finite ∧ φ ∈ L.Cn Y

variable {L}

/-- Every premise is a consequence. -/
theorem subset_Cn : X ⊆ L.Cn X := L.Cn.le_closure X

/-- More premises have more consequences. -/
theorem Cn_mono (h : X ⊆ Y) : L.Cn X ⊆ L.Cn Y := L.Cn.monotone h

/-- The consequences of a set are a theory. -/
theorem isTheory_Cn : L.IsTheory (L.Cn X) := L.Cn.isClosed_closure X

/-- An expansion is a theory. -/
theorem isTheory_expand : L.IsTheory (L.expand K φ) := isTheory_Cn

theorem isTheory_univ : L.IsTheory Set.univ := L.Cn.isClosed_iff.mpr L.Cn.closure_top

/-- A theory is the set of its own consequences. -/
theorem IsTheory.Cn_eq (h : L.IsTheory K) : L.Cn K = K := h.closure_eq

theorem IsTheory.Cn_subset (h : L.IsTheory K) (hX : X ⊆ K) : L.Cn X ⊆ K :=
  h.closure_le_iff.mpr hX

/-- A set is a theory iff it contains all of its consequences. -/
theorem isTheory_iff : L.IsTheory K ↔ ∀ φ ∈ L.Cn K, φ ∈ K := L.Cn.isClosed_iff_closure_le

/-- An intersection of belief sets is a belief set. -/
theorem isTheory_sInter {S : Set (Set F)} (h : ∀ X ∈ S, L.IsTheory X) : L.IsTheory (⋂₀ S) :=
  ClosureOperator.sInf_isClosed h

theorem IsTheory.inter (hX : L.IsTheory X) (hY : L.IsTheory Y) : L.IsTheory (X ∩ Y) :=
  isTheory_iff.mpr fun _ h => ⟨hX.Cn_subset Set.inter_subset_left h,
    hY.Cn_subset Set.inter_subset_right h⟩

theorem Provable.mem (h : L.Provable φ) (hK : L.IsTheory K) : φ ∈ K :=
  hK.Cn_subset (Set.empty_subset K) h

/-! ### Reasoning inside a theory -/

/-- A theory contains an implication iff its expansion by the antecedent contains the consequent. -/
theorem IsTheory.imp_mem (hK : L.IsTheory K) : L.imp φ ψ ∈ K ↔ ψ ∈ L.expand K φ := by
  rw [expand, ← L.imp_mem_Cn', hK.Cn_eq]

theorem IsTheory.mp (hK : L.IsTheory K) (h : L.imp φ ψ ∈ K) (hφ : φ ∈ K) : ψ ∈ K := by
  have := hK.imp_mem.mp h
  rwa [expand, Set.insert_eq_of_mem hφ, hK.Cn_eq] at this

theorem mem_expand_self : φ ∈ L.expand K φ := subset_Cn (Set.mem_insert φ K)

/-- An expansion contains the original set. -/
theorem subset_expand : K ⊆ L.expand K φ := (Set.subset_insert φ K).trans subset_Cn

/-- A larger set has a larger expansion by the same formula. -/
theorem expand_mono (h : K ⊆ X) : L.expand K φ ⊆ L.expand X φ :=
  Cn_mono (Set.insert_subset_insert h)

/-- The expansion of `K` by `φ` is the least theory that contains `K` and `φ`. -/
theorem expand_subset (hX : L.IsTheory X) (hφ : φ ∈ X) (h : K ⊆ X) : L.expand K φ ⊆ X :=
  hX.Cn_subset (Set.insert_subset hφ h)

/-- To expand a theory by one of its members changes nothing. -/
theorem expand_eq_self (hK : L.IsTheory K) (hφ : φ ∈ K) : L.expand K φ = K :=
  (expand_subset hK hφ subset_rfl).antisymm subset_expand

/-- To prove an implication in a theory, prove its conclusion in every larger theory that has the
premise. -/
theorem IsTheory.imp_intro (hK : L.IsTheory K)
    (h : ∀ X, L.IsTheory X → K ⊆ X → φ ∈ X → ψ ∈ X) : L.imp φ ψ ∈ K :=
  hK.imp_mem.mpr (h _ isTheory_expand subset_expand mem_expand_self)

theorem IsTheory.of_not_not (hK : L.IsTheory K) (h : L.neg (L.neg φ) ∈ K) : φ ∈ K :=
  hK.Cn_eq ▸ L.mem_Cn_of_not_not' (hK.Cn_eq.symm ▸ h)

/-- A theory that contains falsity contains everything. -/
theorem IsTheory.of_bot (hK : L.IsTheory K) (h : L.bot ∈ K) (φ : F) : φ ∈ K :=
  hK.of_not_not (hK.imp_intro fun _ _ hX _ => hX h)

theorem IsTheory.of_neg (hK : L.IsTheory K) (h : L.neg φ ∈ K) (hφ : φ ∈ K) (ψ : F) : ψ ∈ K :=
  hK.of_bot (hK.mp h hφ) ψ

/-- Proof by cases in a theory. -/
theorem IsTheory.by_cases (hK : L.IsTheory K) (h₁ : L.imp φ ψ ∈ K)
    (h₂ : L.imp (L.neg φ) ψ ∈ K) : ψ ∈ K := by
  refine hK.of_not_not (hK.imp_intro fun X hX hKX h => hX.mp h (hX.mp (hKX h₂) ?_))
  exact hX.imp_intro fun Y hY hXY hφ => hY.mp (hXY h) (hY.mp (hXY (hKX h₁)) hφ)

theorem IsTheory.neg_neg_mem (hK : L.IsTheory K) : L.neg (L.neg φ) ∈ K ↔ φ ∈ K :=
  ⟨hK.of_not_not, fun h => hK.imp_intro fun _ hX hKX hn => hX.mp hn (hKX h)⟩

/-- A theory contains a conjunction iff it contains both parts. -/
theorem IsTheory.and_mem (hK : L.IsTheory K) : L.and φ ψ ∈ K ↔ φ ∈ K ∧ ψ ∈ K := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · refine hK.of_not_not (hK.imp_intro fun X hX hKX hn => hX.mp (hKX h) ?_)
    exact hX.imp_intro fun Y hY hXY hφ => hY.of_neg (hXY hn) hφ _
  · refine hK.of_not_not (hK.imp_intro fun X hX hKX hn => hX.mp (hKX h) ?_)
    exact hX.imp_intro fun Y hY hXY _ => hXY hn
  · exact hK.imp_intro fun X hX hKX h => hX.mp (hX.mp h (hKX h₁)) (hKX h₂)

theorem IsTheory.or_mem_left (hK : L.IsTheory K) (h : φ ∈ K) : L.or φ ψ ∈ K :=
  hK.imp_intro fun _ hX hKX hn => hX.of_neg hn (hKX h) _

theorem IsTheory.or_mem_right (hK : L.IsTheory K) (h : ψ ∈ K) : L.or φ ψ ∈ K :=
  hK.imp_intro fun _ _ hKX _ => hKX h

theorem IsTheory.top_mem (hK : L.IsTheory K) : L.top ∈ K := hK.imp_intro fun _ _ _ h => h

/-- Expanding by `φ` can only make a theory inconsistent if the theory has `¬φ`. -/
theorem IsTheory.bot_mem_expand (hK : L.IsTheory K) : L.bot ∈ L.expand K φ ↔ L.neg φ ∈ K :=
  hK.imp_mem.symm

theorem expand_and (K : Set F) (φ ψ : F) : L.expand K (L.and φ ψ) = L.expand (L.expand K φ) ψ := by
  apply subset_antisymm
  · exact expand_subset isTheory_expand (isTheory_expand.and_mem.mpr
      ⟨subset_expand mem_expand_self, mem_expand_self⟩) (subset_expand.trans subset_expand)
  · have h := (isTheory_expand (L := L)).and_mem.mp (mem_expand_self (K := K) (φ := L.and φ ψ))
    exact expand_subset isTheory_expand h.2 (expand_subset isTheory_expand h.1 subset_expand)

/-- Formulas are equivalent if they belong to the same theories. -/
theorem equivalent_iff : L.Equivalent φ ψ ↔ ∀ X, L.IsTheory X → (φ ∈ X ↔ ψ ∈ X) := by
  refine ⟨fun h X hX => ⟨hX.mp (h.1.mem hX), hX.mp (h.2.mem hX)⟩, fun h => ⟨?_, ?_⟩⟩
  · exact isTheory_Cn.imp_intro fun X hX _ => (h X hX).mp
  · exact isTheory_Cn.imp_intro fun X hX _ => (h X hX).mpr

theorem Equivalent.refl (φ : F) : L.Equivalent φ φ := equivalent_iff.mpr fun _ _ => Iff.rfl

theorem Equivalent.symm (h : L.Equivalent φ ψ) : L.Equivalent ψ φ := ⟨h.2, h.1⟩

theorem Equivalent.trans (h : L.Equivalent φ ψ) (h' : L.Equivalent ψ χ) : L.Equivalent φ χ :=
  equivalent_iff.mpr fun X hX => (equivalent_iff.mp h X hX).trans (equivalent_iff.mp h' X hX)

theorem Equivalent.expand (h : L.Equivalent φ ψ) (K : Set F) : L.expand K φ = L.expand K ψ :=
  (expand_subset isTheory_expand
    ((equivalent_iff.mp h _ isTheory_expand).mpr mem_expand_self) subset_expand).antisymm
  (expand_subset isTheory_expand
    ((equivalent_iff.mp h _ isTheory_expand).mp mem_expand_self) subset_expand)

/-- The negations of equivalent formulas are equivalent. -/
theorem Equivalent.neg (h : L.Equivalent φ ψ) : L.Equivalent (L.neg φ) (L.neg ψ) := by
  have key : ∀ {φ ψ : F}, L.Equivalent φ ψ → ∀ X, L.IsTheory X → L.neg φ ∈ X → L.neg ψ ∈ X :=
    fun h X hX hn => hX.imp_intro fun Y hY hXY hψ =>
      hY.mp (hXY hn) ((equivalent_iff.mp h Y hY).mpr hψ)
  exact equivalent_iff.mpr fun X hX => ⟨key h X hX, key h.symm X hX⟩

theorem equivalent_neg_neg (φ : F) : L.Equivalent (L.neg (L.neg φ)) φ :=
  equivalent_iff.mpr fun _ hX => hX.neg_neg_mem

/-! ### Maximal consistent theories -/

variable (L) in
/-- A world: a consistent theory that decides every formula. -/
structure IsWorld (M : Set F) : Prop where
  /-- A world is closed under consequence. -/
  isTheory : L.IsTheory M
  /-- A world is consistent. -/
  bot_notMem : L.bot ∉ M
  /-- A world decides every formula. -/
  mem_or_neg_mem : ∀ φ, φ ∈ M ∨ L.neg φ ∈ M

variable (L) in
/-- The type of worlds. -/
abbrev World : Type _ := {M : Set F // L.IsWorld M}

variable (L) in
/-- The worlds in which `φ` is true. -/
def worldsOf (φ : F) : Set L.World := {w | φ ∈ w.1}

variable (L) in
/-- The worlds in which all of `X` is true. -/
def worldsOfSet (X : Set F) : Set L.World := {w | X ⊆ w.1}

variable (L) in
/-- The formulas that are true in all worlds of `S`. For `S` empty these are all formulas. -/
def theoryOf (S : Set L.World) : Set F := {φ | ∀ w ∈ S, φ ∈ w.1}

section World

variable {M : Set F} (hM : L.IsWorld M)
include hM

/-- In a world an implication is true iff the consequent is true whenever the antecedent is. -/
theorem IsWorld.imp_mem : L.imp φ ψ ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  refine ⟨hM.isTheory.mp, fun h => ?_⟩
  rcases hM.mem_or_neg_mem φ with hφ | hφ
  · exact hM.isTheory.imp_intro fun _ _ hX _ => hX (h hφ)
  · exact hM.isTheory.imp_intro fun X hX hMX hφ' => hX.of_neg (hMX hφ) hφ' _

/-- In a world a negation is true iff the formula is not. -/
theorem IsWorld.neg_mem : L.neg φ ∈ M ↔ φ ∉ M :=
  hM.imp_mem.trans (forall_congr' fun _ => iff_of_false hM.bot_notMem id)

/-- In a world a conjunction is true iff both parts are. -/
theorem IsWorld.and_mem : L.and φ ψ ∈ M ↔ φ ∈ M ∧ ψ ∈ M := hM.isTheory.and_mem

/-- In a world a disjunction is true iff one of its parts is. -/
theorem IsWorld.or_mem : L.or φ ψ ∈ M ↔ φ ∈ M ∨ ψ ∈ M := by
  rw [Logic.or, hM.imp_mem, hM.neg_mem, or_iff_not_imp_left]

/-- Worlds are maximal among consistent sets. -/
theorem IsWorld.eq_of_subset (hX : L.bot ∉ L.Cn X) (h : M ⊆ X) : M = X := by
  refine h.antisymm fun φ hφ => (hM.mem_or_neg_mem φ).resolve_right fun hn => hX ?_
  exact isTheory_Cn.mp (subset_Cn (h hn)) (subset_Cn hφ)

end World

theorem mem_theoryOf {S : Set L.World} : φ ∈ L.theoryOf S ↔ ∀ w ∈ S, φ ∈ w.1 := Iff.rfl

/-- What is true in all worlds of a set is a theory. -/
theorem isTheory_theoryOf (S : Set L.World) : L.IsTheory (L.theoryOf S) :=
  isTheory_iff.mpr fun _ h w hw =>
    w.2.isTheory.Cn_subset (fun _ (hψ : _ ∈ L.theoryOf S) => hψ w hw) h

/-- The worlds of a conjunction are the common worlds of its parts. -/
theorem worldsOf_and : L.worldsOf (L.and φ ψ) = L.worldsOf φ ∩ L.worldsOf ψ :=
  Set.ext fun w => w.2.and_mem

/-- The worlds of a disjunction are the worlds of its parts together. -/
theorem worldsOf_or : L.worldsOf (L.or φ ψ) = L.worldsOf φ ∪ L.worldsOf ψ :=
  Set.ext fun w => w.2.or_mem

/-- The worlds of a negation are the worlds in which the formula is not true. -/
theorem worldsOf_neg : L.worldsOf (L.neg φ) = (L.worldsOf φ)ᶜ := Set.ext fun w => w.2.neg_mem

/-- A set of formulas and the set of its consequences have the same worlds. -/
theorem worldsOfSet_Cn : L.worldsOfSet (L.Cn X) = L.worldsOfSet X :=
  Set.ext fun w => ⟨subset_Cn.trans, w.2.isTheory.Cn_subset⟩

/-- The worlds of an expansion are the worlds of the set in which the new formula is true. -/
theorem worldsOfSet_expand :
    L.worldsOfSet (L.expand K φ) = L.worldsOfSet K ∩ L.worldsOf φ := by
  rw [expand, worldsOfSet_Cn]
  exact Set.ext fun w => Set.insert_subset_iff.trans and_comm

/-- The theory of the `φ`-worlds in `S` is the expansion of the theory of `S` by `φ`. -/
theorem theoryOf_inter_worldsOf (S : Set L.World) (φ : F) :
    L.theoryOf (S ∩ L.worldsOf φ) = L.expand (L.theoryOf S) φ := by
  ext ψ
  rw [← (isTheory_theoryOf S).imp_mem]
  exact ⟨fun h w hw => w.2.imp_mem.mpr fun hφ => h w ⟨hw, hφ⟩,
    fun h w hw => w.2.imp_mem.mp (h w hw.1) hw.2⟩

/-- Lindenbaum's lemma. In a compact logic, a formula that does not follow from `X` is false in
some world in which all of `X` is true. -/
theorem Compact.exists_isWorld (hL : L.Compact) (h : φ ∉ L.Cn X) :
    ∃ M, L.IsWorld M ∧ X ⊆ M ∧ φ ∉ M := by
  obtain ⟨M, hXM, hM⟩ := zorn_subset_nonempty {Y | φ ∉ L.Cn Y} (fun c hc hchain hne => by
    refine ⟨⋃₀ c, fun hφ => ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨Y, hY, hfin, hφY⟩ := hL _ _ hφ
    obtain ⟨Z, hZ, hYZ⟩ := hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
      hfin hY
    exact hc hZ (Cn_mono hYZ hφY)) X h
  have hφ : φ ∉ L.Cn M := hM.prop
  have hth : L.IsTheory M := isTheory_iff.mpr fun ψ hψ => by
    refine hM.le_of_ge (y := L.Cn M) (fun h => hφ ?_) subset_Cn hψ
    rwa [isTheory_Cn.Cn_eq] at h
  refine ⟨M, ⟨hth, fun hbot => hφ (subset_Cn (hth.of_bot hbot φ)), fun ψ => ?_⟩, hXM,
    fun h => hφ (subset_Cn h)⟩
  by_contra! hcon
  -- both `ψ` and `¬ψ` would give `φ`, so `φ` follows by cases
  have key : ∀ χ, χ ∉ M → L.imp χ φ ∈ M := fun χ hχ => hth.imp_mem.mpr <| by
    by_contra hn
    exact hχ (hM.le_of_ge (y := insert χ M) hn (Set.subset_insert χ M) (Set.mem_insert χ M))
  exact hφ (subset_Cn (hth.by_cases (key _ hcon.1) (key _ hcon.2)))

/-- In a compact logic, consequence is truth in all worlds of the premises. -/
theorem Compact.theoryOf_worldsOfSet (hL : L.Compact) (X : Set F) :
    L.theoryOf (L.worldsOfSet X) = L.Cn X := by
  refine subset_antisymm (fun φ h => ?_) fun φ h w hw => w.2.isTheory.Cn_subset hw h
  by_contra hφ
  obtain ⟨M, hM, hX, hn⟩ := hL.exists_isWorld hφ
  exact hn (h ⟨M, hM⟩ hX)

theorem Compact.worldsOf_nonempty (hL : L.Compact) :
    (L.worldsOf φ).Nonempty ↔ ¬ L.Provable (L.neg φ) := by
  refine ⟨fun ⟨w, hw⟩ h => w.2.neg_mem.mp (h.mem w.2.isTheory) hw, fun h => ?_⟩
  obtain ⟨M, hM, -, hφ⟩ := hL.exists_isWorld h
  exact ⟨⟨M, hM⟩, not_not.mp (hM.neg_mem.not.mp hφ)⟩

/-- In a compact logic a theory without falsity has a world. -/
theorem Compact.worldsOfSet_nonempty (hL : L.Compact) (hK : L.IsTheory K) (h : L.bot ∉ K) :
    (L.worldsOfSet K).Nonempty := by
  obtain ⟨M, hM, hKM, -⟩ := hL.exists_isWorld (hK.Cn_eq.symm ▸ h)
  exact ⟨⟨M, hM⟩, hKM⟩

theorem Compact.worldsOf_subset (hL : L.Compact) :
    L.worldsOf φ ⊆ L.worldsOf ψ ↔ L.Provable (L.imp φ ψ) := by
  rw [Provable, ← hL.theoryOf_worldsOfSet]
  exact ⟨fun h w _ => w.2.imp_mem.mpr fun hφ => h hφ,
    fun h w hφ => w.2.imp_mem.mp (h w (Set.empty_subset _)) hφ⟩

/-- In a compact logic two formulas are equivalent iff they are true in the same worlds. -/
theorem Compact.equivalent_iff_worldsOf (hL : L.Compact) :
    L.Equivalent φ ψ ↔ L.worldsOf φ = L.worldsOf ψ := by
  rw [Equivalent, ← hL.worldsOf_subset, ← hL.worldsOf_subset, Set.Subset.antisymm_iff]

/-! ### Logics given by a satisfaction relation -/

/-- The logic of a class `W` of worlds, where `sat w φ` means that `φ` is true in `w`: `φ` follows
from `X` if it is true in every world in which all of `X` is true. -/
def ofSat {W : Type*} (sat : W → F → Prop) (bot : F) (imp : F → F → F) (hbot : ∀ w, ¬ sat w bot)
    (himp : ∀ w φ ψ, sat w (imp φ ψ) ↔ (sat w φ → sat w ψ)) : Logic F where
  Cn := .mk₂ (fun X => {φ | ∀ w, (∀ ψ ∈ X, sat w ψ) → sat w φ}) (fun _ _ h _ hw => hw _ h)
    fun _ _ h _ hφ w hw => hφ w fun _ hψ => h hψ w hw
  bot := bot
  imp := imp
  imp_mem_Cn' {X φ ψ} := by
    refine forall_congr' fun w => ?_
    rw [himp]
    simp only [Set.mem_insert_iff, forall_eq_or_imp]
    tauto
  mem_Cn_of_not_not' {X φ} h w hw := by
    have := h w hw
    rw [himp, himp] at this
    by_contra hn
    exact hbot w (this fun h => absurd h hn)

section ofSat

variable {W : Type*} {sat : W → F → Prop} {bot : F} {imp : F → F → F} {hbot : ∀ w, ¬ sat w bot}
  {himp : ∀ w φ ψ, sat w (imp φ ψ) ↔ (sat w φ → sat w ψ)}

/-- In a logic given by a satisfaction relation, consequence is truth in all models of the
premises. -/
theorem mem_Cn_ofSat :
    φ ∈ (ofSat sat bot imp hbot himp).Cn X ↔ ∀ w, (∀ ψ ∈ X, sat w ψ) → sat w φ := Iff.rfl

theorem sat_neg (w : W) : sat w ((ofSat sat bot imp hbot himp).neg φ) ↔ ¬ sat w φ :=
  (himp w _ _).trans (forall_congr' fun _ => iff_of_false (hbot w) id)

theorem sat_and (w : W) :
    sat w ((ofSat sat bot imp hbot himp).and φ ψ) ↔ sat w φ ∧ sat w ψ := by
  refine (sat_neg w).trans ((not_congr ((himp w _ _).trans
    (imp_congr_right fun _ => sat_neg w))).trans ?_)
  tauto

/-- In a logic given by a satisfaction relation, the formulas true at a point are a world. -/
theorem isWorld_ofSat (w : W) : (ofSat sat bot imp hbot himp).IsWorld {φ | sat w φ} where
  isTheory := isTheory_iff.mpr fun _ h => h w fun _ hψ => hψ
  bot_notMem := hbot w
  mem_or_neg_mem φ := (em (sat w φ)).imp_right (sat_neg w).mpr

/-- With finitely many worlds the logic is compact. -/
theorem compact_ofSat [Finite W] : (ofSat sat bot imp hbot himp).Compact := by
  classical
  intro X φ h
  have key : ∀ w, ∃ ψ, (ψ ∈ X ∧ ¬ sat w ψ) ∨ ∀ ψ ∈ X, sat w ψ := fun w => by
    by_cases hw : ∀ ψ ∈ X, sat w ψ
    · exact ⟨bot, .inr hw⟩
    · push Not at hw
      exact hw.imp fun ψ hψ => .inl hψ
  choose f hf using key
  refine ⟨Set.range f ∩ X, Set.inter_subset_right, (Set.finite_range f).inter_of_left X,
    fun w hw => ?_⟩
  rcases hf w with h' | h'
  · exact absurd (hw _ ⟨⟨w, rfl⟩, h'.1⟩) h'.2
  · exact h w h'

end ofSat

end Logic

/-! ### Classical propositional logic -/

/-- Formulas of propositional logic over the atoms `α`. -/
inductive Formula (α : Type*) where
  /-- An atomic formula. -/
  | atom (a : α)
  /-- Falsity. -/
  | bot
  /-- Material implication. -/
  | imp (φ ψ : Formula α)
  deriving DecidableEq

namespace Formula

variable {α : Type*}

/-- Truth in a valuation, as a Boolean. -/
def eval (v : α → Bool) : Formula α → Bool
  | atom a => v a
  | bot => false
  | imp φ ψ => !φ.eval v || ψ.eval v

/-- The valuations that make `φ` true. -/
def models (φ : Formula α) : Set (α → Bool) := {v | φ.eval v = true}

variable (α) in
/-- Classical propositional logic: the worlds are the valuations. -/
def classical : Logic (Formula α) :=
  .ofSat (fun v φ => φ.eval v = true) bot imp (by simp [eval]) (by simp [eval, imp_iff_not_or])

theorem mem_Cn_classical {X : Set (Formula α)} {φ : Formula α} :
    φ ∈ (classical α).Cn X ↔ ∀ v, (∀ ψ ∈ X, ψ.eval v = true) → φ.eval v = true := Iff.rfl

theorem continuous_eval (φ : Formula α) : Continuous fun v : α → Bool => φ.eval v := by
  induction φ with
  | atom a => exact continuous_apply a
  | bot => exact continuous_const
  | imp φ ψ ihφ ihψ =>
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => !p.1 || p.2)).comp
      (ihφ.prodMk ihψ)

/-- Classical propositional logic is compact, for any number of atoms. -/
theorem compact_classical : (classical α).Compact := by
  intro X φ h
  have hcl : ∀ ψ : X, IsClosed ψ.1.models := fun ψ =>
    (isClosed_discrete {true}).preimage ψ.1.continuous_eval
  have hK : IsCompact {v : α → Bool | φ.eval v = false} :=
    ((isClosed_discrete {false}).preimage φ.continuous_eval).isCompact
  obtain ⟨u, hu⟩ := hK.elim_finite_subfamily_closed _ hcl (by
    refine Set.disjoint_left.mpr fun v hv hX => ?_
    have := h v fun ψ hψ => Set.mem_iInter.mp hX ⟨ψ, hψ⟩
    exact absurd (hv.symm.trans this) (by decide))
  refine ⟨(↑) '' (u : Set X), by rintro _ ⟨ψ, -, rfl⟩; exact ψ.2, u.finite_toSet.image _, ?_⟩
  intro v hv
  by_contra hn
  have hv' : v ∈ {v | φ.eval v = false} := by simpa using hn
  refine Set.disjoint_left.mp hu hv' ?_
  exact Set.mem_iInter₂.mpr fun ψ hψ => hv _ ⟨ψ, hψ, rfl⟩

/-- Read a propositional formula in any logic, with formulas of that logic for the atoms. -/
def toLogic {F : Type*} (L : Logic F) (f : α → F) : Formula α → F
  | atom a => f a
  | bot => L.bot
  | imp φ ψ => L.imp (φ.toLogic L f) (ψ.toLogic L f)

end Formula

/-- A compact logic contains classical propositional logic: classical consequences of `X` are
consequences of `X`, whatever is put for the atoms. -/
theorem Logic.Compact.supraclassical {F α : Type*} {L : Logic F} (hL : L.Compact) (f : α → F)
    {X : Set (Formula α)} {φ : Formula α} (h : φ ∈ (Formula.classical α).Cn X) :
    φ.toLogic L f ∈ L.Cn (Formula.toLogic L f '' X) := by
  classical
  rw [← hL.theoryOf_worldsOfSet]
  intro w hw
  have key : ∀ ψ : Formula α,
      ψ.eval (fun a => decide (f a ∈ w.1)) = true ↔ ψ.toLogic L f ∈ w.1 := by
    intro ψ
    induction ψ with
    | atom a => simp [Formula.eval, Formula.toLogic]
    | bot => simpa [Formula.eval, Formula.toLogic] using w.2.bot_notMem
    | imp ψ χ ihψ ihχ =>
      rw [Formula.toLogic, w.2.imp_mem, ← ihψ, ← ihχ]
      simp [Formula.eval, imp_iff_not_or]
  exact (key φ).mp (h _ fun ψ hψ => (key ψ).mpr (hw ⟨ψ, hψ, rfl⟩))

end BeliefRevision
