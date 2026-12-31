/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefRevision.Grove

/-!
# Partial meet contraction

A *remainder* of `K` by `φ` is a maximal subset of `K` that does not imply `φ`. The set of these is
written `K ⊥ φ`. A selection function picks some of them, the best ones, and partial meet
contraction gives their intersection.

* `isBasicContraction_iff_partialMeet`: in a compact logic, a function satisfies the six basic
  postulates for contraction if and only if it is a partial meet contraction.
* `isContraction_iff_partialMeet`: it satisfies all eight postulates if and only if it is a partial
  meet contraction whose selection function picks the best remainders according to a transitive
  relation.
* `mem_remainders_iff`: the remainders of `K` by a belief `φ` are the sets `K ∩ M`, where `M` is a
  world in which `φ` is false.
* `fullMeet_eq`: if all remainders are picked, only those beliefs survive that follow from `¬φ`.
* `levi_fullMeet_eq`: revision by way of such a contraction forgets all old beliefs.

The first two are the representation theorems of Alchourrón, Gärdenfors and Makinson.

## References

* C. E. Alchourrón, P. Gärdenfors, D. Makinson, *On the logic of theory change: partial meet
  contraction and revision functions*, Journal of Symbolic Logic 50 (1985)
-/

@[expose] public section

namespace BeliefRevision

open Logic

variable {F : Type*} (L : Logic F) (K : Set F)

/-- The remainder set `K ⊥ φ`: the maximal subsets of `K` that do not imply `φ`. -/
def remainders (φ : F) : Set (Set F) := {X | Maximal (fun Y => Y ⊆ K ∧ φ ∉ L.Cn Y) X}

/-- A selection function for `K`: from each remainder set of `K` that is not empty it picks at least
one remainder. If there are no remainders, it gives `K` itself. -/
structure IsSelection (γ : Set (Set F) → Set (Set F)) : Prop where
  /-- Only remainders are picked. -/
  subset : ∀ φ, (remainders L K φ).Nonempty → γ (remainders L K φ) ⊆ remainders L K φ
  /-- At least one is picked. -/
  nonempty : ∀ φ, (remainders L K φ).Nonempty → (γ (remainders L K φ)).Nonempty
  /-- If there is nothing to pick from, the result is `K`. -/
  empty : γ ∅ = {K}

/-- Partial meet contraction: the intersection of the remainders that `γ` picks. -/
def partialMeet (γ : Set (Set F) → Set (Set F)) (φ : F) : Set F := ⋂₀ γ (remainders L K φ)

/-- The selection function `γ` picks the best remainders according to the relation `R`, where
`R Y X` means that `X` is at least as good as `Y`. -/
def IsRelational (R : Set F → Set F → Prop) (γ : Set (Set F) → Set (Set F)) : Prop :=
  ∀ φ, (remainders L K φ).Nonempty →
    γ (remainders L K φ) = {X ∈ remainders L K φ | ∀ Y ∈ remainders L K φ, R Y X}

variable {L K} {X Y : Set F} {φ ψ χ : F} {γ : Set (Set F) → Set (Set F)}

/-! ### Remainders -/

theorem maximal_of_mem_remainders (h : X ∈ remainders L K φ) :
    Maximal (fun Y => Y ⊆ K ∧ φ ∉ L.Cn Y) X := h

theorem subset_of_mem_remainders (h : X ∈ remainders L K φ) : X ⊆ K :=
  (maximal_of_mem_remainders h).prop.1

theorem notMem_of_mem_remainders (h : X ∈ remainders L K φ) : φ ∉ X :=
  fun hφ => (maximal_of_mem_remainders h).prop.2 (subset_Cn hφ)

/-- A remainder of a theory is a theory. -/
theorem isTheory_of_mem_remainders (hK : L.IsTheory K) (h : X ∈ remainders L K φ) :
    L.IsTheory X :=
  have hm := maximal_of_mem_remainders h
  isTheory_iff.mpr fun _ hψ => hm.le_of_ge (y := L.Cn X)
    ⟨hK.Cn_subset hm.prop.1, isTheory_Cn.Cn_eq.symm ▸ hm.prop.2⟩ subset_Cn hψ

/-- In a compact logic, a subset of `K` that does not imply `φ` extends to a remainder. -/
theorem _root_.BeliefRevision.Logic.Compact.exists_remainder (hL : L.Compact) (hX : X ⊆ K)
    (h : φ ∉ L.Cn X) : ∃ Y ∈ remainders L K φ, X ⊆ Y := by
  obtain ⟨M, hXM, hM⟩ := zorn_subset_nonempty {Y | Y ⊆ K ∧ φ ∉ L.Cn Y} (fun c hc hchain hne => by
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun Y hY => (hc hY).1, fun hφ => ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨Y, hY, hfin, hφY⟩ := hL _ _ hφ
    obtain ⟨Z, hZ, hYZ⟩ := hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
      hfin hY
    exact (hc hZ).2 (Cn_mono hYZ hφY)) X ⟨hX, h⟩
  exact ⟨M, hM, hXM⟩

/-- There are remainders, unless `φ` is a theorem of the logic. -/
theorem _root_.BeliefRevision.Logic.Compact.remainders_nonempty (hL : L.Compact) :
    (remainders L K φ).Nonempty ↔ ¬ L.Provable φ :=
  ⟨fun ⟨_, hX⟩ h => (maximal_of_mem_remainders hX).prop.2 (Cn_mono (Set.empty_subset _) h), fun h =>
    let ⟨Y, hY, _⟩ := hL.exists_remainder (Set.empty_subset K) h; ⟨Y, hY⟩⟩

/-- A theorem follows from every subset of `K`, so there are no remainders. -/
theorem remainders_eq_empty (h : L.Provable φ) : remainders L K φ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hX =>
    (maximal_of_mem_remainders hX).prop.2 (Cn_mono (Set.empty_subset _) h)

/-- If `φ` is not believed, `K` is the only remainder. -/
theorem remainders_eq_singleton (hK : L.IsTheory K) (h : φ ∉ K) : remainders L K φ = {K} := by
  have hK' : K ⊆ K ∧ φ ∉ L.Cn K := ⟨subset_rfl, hK.Cn_eq.symm ▸ h⟩
  ext X
  refine ⟨fun hX => ?_, by
    rintro rfl; exact ⟨hK', fun _ hY _ => hY.1⟩⟩
  have hm := maximal_of_mem_remainders hX
  exact hm.prop.1.antisymm (hm.le_of_ge hK' hm.prop.1)

/-- If a remainder by `φ` lacks the belief `χ`, it contains `χ → φ`. -/
theorem imp_mem_of_mem_remainders (hK : L.IsTheory K) (h : X ∈ remainders L K φ)
    (hχ : χ ∈ K) (hχX : χ ∉ X) : L.imp χ φ ∈ X := by
  have hm := maximal_of_mem_remainders h
  rw [(isTheory_of_mem_remainders hK h).imp_mem]
  by_contra hn
  exact hχX (hm.le_of_ge (y := insert χ X) ⟨Set.insert_subset hχ hm.prop.1, hn⟩
    (Set.subset_insert χ X) (Set.mem_insert χ X))

/-- The remainders of `K` by a belief `φ` are the sets `K ∩ M` for the worlds `M` in which `φ` is
false. -/
theorem mem_remainders_iff (hL : L.Compact) (hK : L.IsTheory K) (hφ : φ ∈ K) :
    X ∈ remainders L K φ ↔ ∃ M, L.IsWorld M ∧ φ ∉ M ∧ X = K ∩ M := by
  constructor
  · intro h
    obtain ⟨M, hM, hXM, hφM⟩ := hL.exists_isWorld (maximal_of_mem_remainders h).prop.2
    have hsub : X ⊆ K ∩ M := Set.subset_inter (maximal_of_mem_remainders h).prop.1 hXM
    refine ⟨M, hM, hφM, hsub.antisymm
      ((maximal_of_mem_remainders h).le_of_ge ⟨Set.inter_subset_left, fun hn => ?_⟩ hsub)⟩
    exact hφM (hM.isTheory.Cn_subset Set.inter_subset_right hn)
  · rintro ⟨M, hM, hφM, rfl⟩
    refine ⟨⟨Set.inter_subset_left, fun hn =>
      hφM (hM.isTheory.Cn_subset Set.inter_subset_right hn)⟩, fun Y hY hsub χ hχ => ?_⟩
    refine ⟨hY.1 hχ, by_contra fun hχM => hY.2 ?_⟩
    have : L.imp χ φ ∈ K ∩ M :=
      ⟨hK.imp_intro fun _ _ hKX _ => hKX hφ, hM.imp_mem.mpr fun h => absurd h hχM⟩
    exact isTheory_Cn.mp (subset_Cn (hsub this)) (subset_Cn hχ)

/-- Different worlds outside `K` give different remainders. -/
theorem eq_of_inter_eq (hK : L.IsTheory K) {M N : Set F} (hM : L.IsWorld M) (hN : L.IsWorld N)
    (hKM : ¬ K ⊆ M) (hKN : ¬ K ⊆ N) (h : K ∩ M = K ∩ N) : M = N := by
  obtain ⟨χ, hχ, hχM⟩ := Set.not_subset.mp hKM
  obtain ⟨ξ, hξ, hξN⟩ := Set.not_subset.mp hKN
  have hξM : ξ ∉ M := fun hn => hξN (h.subset ⟨hξ, hn⟩).2
  refine hM.eq_of_subset (hN.isTheory.Cn_eq.symm ▸ hN.bot_notMem) fun θ hθ => ?_
  have : L.or ξ θ ∈ K ∩ N := h ▸ ⟨hK.or_mem_left hξ, hM.or_mem.mpr (.inr hθ)⟩
  exact (hN.or_mem.mp this.2).resolve_left hξN

/-- The remainders by a conjunction of beliefs are the remainders by its members. -/
theorem remainders_and (hK : L.IsTheory K) (hφ : φ ∈ K) (hψ : ψ ∈ K) :
    remainders L K (L.and φ ψ) = remainders L K φ ∪ remainders L K ψ := by
  have hand : ∀ {X}, L.and φ ψ ∈ L.Cn X ↔ φ ∈ L.Cn X ∧ ψ ∈ L.Cn X := isTheory_Cn.and_mem
  ext X
  constructor
  · intro h
    have hm := maximal_of_mem_remainders h
    by_cases hX : φ ∈ L.Cn X
    · have hψX : ψ ∉ L.Cn X := fun hn => hm.prop.2 (hand.mpr ⟨hX, hn⟩)
      exact .inr ⟨⟨hm.prop.1, hψX⟩, fun Y hY hXY =>
        hm.le_of_ge ⟨hY.1, fun hn => hY.2 (hand.mp hn).2⟩ hXY⟩
    · exact .inl ⟨⟨hm.prop.1, hX⟩, fun Y hY hXY =>
        hm.le_of_ge ⟨hY.1, fun hn => hY.2 (hand.mp hn).1⟩ hXY⟩
  · -- if `X` is a remainder by `φ`, then `φ → ψ` is in `X`, so what implies `φ` implies `ψ`
    have key : ∀ {φ ψ : F}, ψ ∈ K → X ∈ remainders L K φ → ∀ Y, X ⊆ Y →
        φ ∈ L.Cn Y → ψ ∈ L.Cn Y := by
      intro φ ψ hψ h Y hXY hφY
      refine isTheory_Cn.mp (subset_Cn (hXY ?_)) hφY
      by_contra hn
      have hX := isTheory_of_mem_remainders hK h
      have h' := imp_mem_of_mem_remainders hK h
        (hK.imp_intro fun _ _ hKX _ => hKX hψ : L.imp φ ψ ∈ K) hn
      refine notMem_of_mem_remainders h (hX.of_not_not (hX.imp_intro fun Z hZ hXZ hnφ => ?_))
      exact hZ.mp hnφ (hZ.mp (hXZ h') (hZ.imp_intro fun W hW hZW hφ => hW.of_neg (hZW hnφ) hφ _))
    rintro (h | h)
    · have hm := maximal_of_mem_remainders h
      refine ⟨⟨hm.prop.1, fun hn => hm.prop.2 (hand.mp hn).1⟩, fun Y hY hXY => ?_⟩
      exact hm.le_of_ge ⟨hY.1, fun hn =>
        hY.2 (hand.mpr ⟨hn, key hψ h Y hXY hn⟩)⟩ hXY
    · have hm := maximal_of_mem_remainders h
      refine ⟨⟨hm.prop.1, fun hn => hm.prop.2 (hand.mp hn).2⟩, fun Y hY hXY => ?_⟩
      exact hm.le_of_ge ⟨hY.1, fun hn =>
        hY.2 (hand.mpr ⟨key hφ h Y hXY hn, hn⟩)⟩ hXY

/-- Two beliefs with the same remainders are equivalent. -/
theorem equivalent_of_remainders_eq (hL : L.Compact)
    (h : remainders L K φ = remainders L K ψ) (hφ : φ ∈ K) (hψ : ψ ∈ K) : L.Equivalent φ ψ := by
  have key : ∀ {φ ψ : F}, remainders L K φ = remainders L K ψ → φ ∈ K →
      L.Provable (L.imp φ ψ) := fun {φ ψ} h hφ => by
    by_contra hn
    rw [Provable, L.imp_mem_Cn'] at hn
    obtain ⟨Y, hY, hsub⟩ := hL.exists_remainder (K := K) (by simpa using hφ) hn
    exact notMem_of_mem_remainders (h.symm ▸ hY) (hsub (Set.mem_insert φ ∅))
  exact ⟨key h hφ, key h.symm hψ⟩

/-! ### The basic postulates -/

/-- Contraction by a theorem changes nothing. -/
theorem partialMeet_of_provable (hγ : IsSelection L K γ) (h : L.Provable φ) :
    partialMeet L K γ φ = K := by
  rw [partialMeet, remainders_eq_empty h, hγ.empty, Set.sInter_singleton]

/-- Contraction of a theory by a formula that is not in it changes nothing. -/
theorem partialMeet_of_notMem (hγ : IsSelection L K γ) (hK : L.IsTheory K) (h : φ ∉ K) :
    partialMeet L K γ φ = K := by
  have h' := remainders_eq_singleton hK h
  have hne : (remainders L K φ).Nonempty := h' ▸ Set.singleton_nonempty K
  have hsub := hγ.subset φ hne
  have : γ (remainders L K φ) = {K} :=
    ((Set.subset_singleton_iff_eq.mp (hsub.trans h'.subset)).resolve_left
      (hγ.nonempty φ hne).ne_empty)
  rw [partialMeet, this, Set.sInter_singleton]

/-- Partial meet contraction satisfies the basic postulates. -/
theorem IsSelection.isBasicContraction (hγ : IsSelection L K γ) (hL : L.Compact)
    (hK : L.IsTheory K) : IsBasicContraction L K (partialMeet L K γ) := by
  have hsub : ∀ φ, partialMeet L K γ φ ⊆ K := fun φ => by
    by_cases h : L.Provable φ
    · exact (partialMeet_of_provable hγ h).subset
    · have hne := (hL.remainders_nonempty (K := K)).mpr h
      obtain ⟨X, hX⟩ := hγ.nonempty φ hne
      exact fun χ hχ => subset_of_mem_remainders (hγ.subset φ hne hX) (hχ X hX)
  have hclosed : ∀ φ, L.IsTheory (partialMeet L K γ φ) := fun φ => by
    by_cases h : L.Provable φ
    · rwa [partialMeet_of_provable hγ h]
    · exact isTheory_sInter fun X hX => isTheory_of_mem_remainders hK
        (hγ.subset φ (hL.remainders_nonempty.mpr h) hX)
  refine ⟨hclosed, hsub, fun φ => partialMeet_of_notMem hγ hK, fun φ h hφ => ?_, fun φ χ hχ => ?_,
    fun φ ψ h => ?_⟩
  · have hne := (hL.remainders_nonempty (K := K)).mpr h
    obtain ⟨X, hX⟩ := hγ.nonempty φ hne
    exact notMem_of_mem_remainders (hγ.subset φ hne hX) (hφ X hX)
  · by_cases h : φ ∈ K
    · by_cases hp : L.Provable φ
      · exact subset_expand ((partialMeet_of_provable hγ hp).symm ▸ hχ)
      -- each remainder has `φ → χ`, because otherwise it would have `φ`
      refine (hclosed φ).imp_mem.mp fun X hX => ?_
      have hXr := hγ.subset φ (hL.remainders_nonempty.mpr hp) hX
      obtain ⟨M, hM, hφM, rfl⟩ := (mem_remainders_iff hL hK h).mp hXr
      exact ⟨hK.imp_intro fun _ _ hKX _ => hKX hχ, hM.imp_mem.mpr fun h => absurd h hφM⟩
    · exact subset_expand ((partialMeet_of_notMem hγ hK h).symm ▸ hχ)
  · have : remainders L K φ = remainders L K ψ := by
      have h' : ∀ Y : Set F, φ ∈ L.Cn Y ↔ ψ ∈ L.Cn Y :=
        fun Y => equivalent_iff.mp h _ isTheory_Cn
      simp only [remainders, h']
    rw [partialMeet, partialMeet, this]

/-- The selection function that belongs to a contraction: from `K ⊥ φ` it picks the remainders that
contain `K ÷ φ`. -/
noncomputable def selectionOf (L : Logic F) (K : Set F) (c : F → Set F) (S : Set (Set F)) :
    Set (Set F) :=
  open Classical in
  if S = ∅ then {K} else {X ∈ S | ∃ φ, remainders L K φ = S ∧ c φ ⊆ X}

/-- The representation theorem for the basic postulates: in a compact logic these postulates hold
exactly for the partial meet contractions. -/
theorem isBasicContraction_iff_partialMeet (hL : L.Compact) (hK : L.IsTheory K)
    {c : F → Set F} :
    IsBasicContraction L K c ↔ ∃ γ, IsSelection L K γ ∧ c = partialMeet L K γ := by
  refine ⟨fun hc => ⟨selectionOf L K c, ?_, ?_⟩, by
    rintro ⟨γ, hγ, rfl⟩; exact hγ.isBasicContraction hL hK⟩
  · refine ⟨fun φ hne => ?_, fun φ hne => ?_, by simp [selectionOf]⟩
    · rw [selectionOf, ite_eq_right hne.ne_empty]; exact fun X hX => hX.1
    · rw [selectionOf, ite_eq_right hne.ne_empty]
      have hφ := hc.success φ (hL.remainders_nonempty.mp hne)
      rw [← (hc.closure φ).Cn_eq] at hφ
      obtain ⟨X, hX, hsub⟩ := hL.exists_remainder (hc.inclusion φ) hφ
      exact ⟨X, hX, φ, rfl, hsub⟩
  funext φ
  by_cases hp : L.Provable φ
  · rw [hc.eq_of_provable hp, partialMeet, remainders_eq_empty hp, selectionOf, ite_eq_left rfl,
      Set.sInter_singleton]
  have hne := (hL.remainders_nonempty (K := K)).mpr hp
  rw [partialMeet, selectionOf, ite_eq_right hne.ne_empty]
  apply subset_antisymm
  · rintro χ hχ X ⟨hX, ψ, hψ, hsub⟩
    -- `ψ` has the same remainders as `φ`, so it is contracted in the same way
    suffices c ψ = c φ from hsub (this ▸ hχ)
    by_cases hφK : φ ∈ K
    · have hψK : ψ ∈ K := by
        by_contra hn
        rw [remainders_eq_singleton hK hn] at hψ
        exact notMem_of_mem_remainders (hψ ▸ rfl : K ∈ remainders L K φ) hφK
      exact (hc.extensionality _ _ (equivalent_of_remainders_eq hL hψ.symm hφK hψK)).symm
    · have hψK : ψ ∉ K := by
        rw [remainders_eq_singleton hK hφK] at hψ
        exact notMem_of_mem_remainders (hψ ▸ rfl : K ∈ remainders L K ψ)
      rw [hc.vacuity φ hφK, hc.vacuity ψ hψK]
  · intro χ hχ
    by_cases hφK : φ ∈ K
    swap
    · rw [hc.vacuity φ hφK]
      refine hχ K ⟨?_, φ, rfl, hc.inclusion φ⟩
      rw [remainders_eq_singleton hK hφK]; rfl
    have hχK : χ ∈ K := by
      have hφ := hc.success φ hp
      rw [← (hc.closure φ).Cn_eq] at hφ
      obtain ⟨X, hX, hsub⟩ := hL.exists_remainder (hc.inclusion φ) hφ
      exact subset_of_mem_remainders hX (hχ X ⟨hX, φ, rfl, hsub⟩)
    by_contra hn
    -- otherwise some remainder contains `K ÷ φ` and `χ → φ`, and so not `χ`
    have hC := hc.closure φ
    have hins : φ ∉ L.Cn (insert (L.imp χ φ) (c φ)) := fun h => hn <| by
      have h₁ : L.imp (L.imp χ φ) φ ∈ c φ := hC.imp_mem.mpr h
      refine hC.of_not_not (hC.imp_intro fun X hX hcX hnχ => ?_)
      have hφX := hX.mp (hcX h₁) (hX.imp_intro fun Y hY hXY h => hY.of_neg (hXY hnχ) h _)
      exact hX.mp hnχ (hX.mp (hcX (hc.imp_mem φ hχK)) hφX)
    obtain ⟨X, hX, hsub⟩ := hL.exists_remainder (K := K) (Set.insert_subset
      (hK.imp_intro fun _ _ hKX _ => hKX hφK) (hc.inclusion φ)) hins
    have hXχ := hχ X ⟨hX, φ, rfl, (Set.subset_insert _ _).trans hsub⟩
    exact notMem_of_mem_remainders hX <|
      (isTheory_of_mem_remainders hK hX).mp (hsub (Set.mem_insert _ _)) hXχ

/-! ### The supplementary postulates -/

/-- If the selection picks the best remainders by some relation, `(K⁻7)` holds. -/
theorem IsRelational.conj_overlap {R : Set F → Set F → Prop} (hR : IsRelational L K R γ)
    (hγ : IsSelection L K γ) (hL : L.Compact) (hK : L.IsTheory K) (φ ψ : F) :
    partialMeet L K γ φ ∩ partialMeet L K γ ψ ⊆ partialMeet L K γ (L.and φ ψ) := by
  have hsub := (hγ.isBasicContraction hL hK).inclusion φ
  by_cases hmem : L.and φ ψ ∈ K
  swap
  · rw [partialMeet_of_notMem hγ hK hmem]; exact Set.inter_subset_left.trans hsub
  obtain ⟨hφ, hψ⟩ := hK.and_mem.mp hmem
  by_cases hp : L.Provable (L.and φ ψ)
  · rw [partialMeet_of_provable hγ hp]; exact Set.inter_subset_left.trans hsub
  rintro χ ⟨h₁, h₂⟩ X hX
  rw [hR _ (hL.remainders_nonempty.mpr hp), remainders_and hK hφ hψ] at hX
  obtain ⟨hX | hX, hbest⟩ := hX
  · exact h₁ X (hR φ ⟨X, hX⟩ ▸ ⟨hX, fun Y hY => hbest Y (.inl hY)⟩)
  · exact h₂ X (hR ψ ⟨X, hX⟩ ▸ ⟨hX, fun Y hY => hbest Y (.inr hY)⟩)

/-- If the relation is transitive, `(K⁻8)` holds too. -/
theorem IsRelational.isContraction {R : Set F → Set F → Prop} (hR : IsRelational L K R γ)
    (htrans : ∀ X Y Z, R X Y → R Y Z → R X Z) (hγ : IsSelection L K γ) (hL : L.Compact)
    (hK : L.IsTheory K) : IsContraction L K (partialMeet L K γ) where
  toIsBasicContraction := hγ.isBasicContraction hL hK
  conj_overlap := hR.conj_overlap hγ hL hK
  conj_inclusion φ ψ h := by
    by_cases hφ : φ ∈ K
    swap
    · rw [partialMeet_of_notMem hγ hK hφ]
      exact (hγ.isBasicContraction hL hK).inclusion _
    by_cases hψ : ψ ∈ K
    swap
    · rw [partialMeet_of_notMem hγ hK fun hn => hψ (hK.and_mem.mp hn).2] at h
      exact absurd hφ h
    by_cases hp : L.Provable (L.and φ ψ)
    · rw [partialMeet_of_provable hγ hp] at h
      exact absurd hφ h
    have hne := (hL.remainders_nonempty (K := K)).mpr hp
    simp only [partialMeet, Set.mem_sInter, not_forall] at h
    obtain ⟨X, hX, hφX⟩ := h
    rw [hR _ hne, remainders_and hK hφ hψ] at hX
    have hXφ : X ∈ remainders L K φ := by
      refine hX.1.elim id fun hXψ => ?_
      obtain ⟨M, hM, -, rfl⟩ := (mem_remainders_iff hL hK hψ).mp hXψ
      exact (mem_remainders_iff hL hK hφ).mpr ⟨M, hM, fun hn => hφX ⟨hφ, hn⟩, rfl⟩
    -- the best remainders by `φ` are at least as good as `X`, and so best among all
    intro χ hχ Y hY
    rw [hR φ ⟨X, hXφ⟩] at hY
    refine hχ Y ?_
    rw [hR _ hne, remainders_and hK hφ hψ]
    exact ⟨.inl hY.1, fun Z hZ => htrans Z X Y (hX.2 Z hZ) (hY.2 X hXφ)⟩

/-- The relation on remainders that belongs to a plausibility order on worlds. The set `K` itself is
above everything. -/
def remainderLE (L : Logic F) (K : Set F) (le : L.World → L.World → Prop) (Y X : Set F) : Prop :=
  X = K ∨ ∃ M N : L.World, ¬ K ⊆ M.1 ∧ ¬ K ⊆ N.1 ∧ X = K ∩ M.1 ∧ Y = K ∩ N.1 ∧ le M N

/-- The representation theorem for all eight postulates: in a compact logic, they hold exactly for
the transitively relational partial meet contractions. -/
theorem isContraction_iff_partialMeet (hL : L.Compact) (hK : L.IsTheory K) {c : F → Set F} :
    IsContraction L K c ↔ ∃ γ R, IsSelection L K γ ∧ (∀ X Y Z, R X Y → R Y Z → R X Z) ∧
      IsRelational L K R γ ∧ c = partialMeet L K γ := by
  classical
  refine ⟨fun hc => ?_, by
    rintro ⟨γ, R, hγ, htrans, hR, rfl⟩; exact hR.isContraction htrans hγ hL hK⟩
  have hr := hc.isRevision_levi
  have hle := hr.isTotalPreorder_order hL
  set R := remainderLE L K hr.order with hRdef
  let γ : Set (Set F) → Set (Set F) := fun S => if S = ∅ then {K} else {X ∈ S | ∀ Y ∈ S, R Y X}
  have hγR : IsRelational L K R γ := fun φ hne => ite_eq_right hne.ne_empty
  have htrans : ∀ X Y Z, R X Y → R Y Z → R X Z := by
    rintro X Y Z hXY (rfl | ⟨M, N, hM, hN, rfl, rfl, hMN⟩)
    · exact .inl rfl
    rcases hXY with h | ⟨N', P, hN', hP, h, rfl, hNP⟩
    · exact absurd (Set.inter_eq_left.mp h) hN
    · obtain rfl : N = N' := Subtype.ext (eq_of_inter_eq hK N.2 N'.2 hN hN' h)
      exact .inr ⟨M, P, hM, hP, rfl, rfl, hle.trans hMN hNP⟩
  -- the best remainders by a belief `φ` belong to the most plausible worlds without `φ`
  have hbest : ∀ φ ∈ K, ∀ M : L.World, φ ∉ M.1 →
      (K ∩ M.1 ∈ γ (remainders L K φ) ↔ levi L c (L.neg φ) ⊆ M.1) := by
    intro φ hφ M hM
    have hMr : K ∩ M.1 ∈ remainders L K φ := (mem_remainders_iff hL hK hφ).mpr ⟨M.1, M.2, hM, rfl⟩
    have hmin : M ∈ minimals hr.order (L.worldsOf (L.neg φ)) ↔ levi L c (L.neg φ) ⊆ M.1 := by
      rw [hr.minimals_order hL]; rfl
    rw [hγR φ ⟨_, hMr⟩, ← hmin, hle.mem_minimals]
    refine ⟨fun h => ⟨M.2.neg_mem.mpr hM, fun N hN => ?_⟩, fun h => ⟨hMr, fun Y hY => ?_⟩⟩
    · have hN' : φ ∉ N.1 := N.2.neg_mem.mp hN
      have hNr := (mem_remainders_iff hL hK hφ).mpr ⟨N.1, N.2, hN', rfl⟩
      rcases h.2 _ hNr with h' | ⟨M', N'', hM', hN'', h₁, h₂, h₃⟩
      · exact absurd (Set.inter_eq_left.mp h' hφ) hM
      · obtain rfl : M = M' := Subtype.ext (eq_of_inter_eq hK M.2 M'.2 (fun h => hM (h hφ)) hM' h₁)
        obtain rfl : N = N'' :=
          Subtype.ext (eq_of_inter_eq hK N.2 N''.2 (fun h => hN' (h hφ)) hN'' h₂)
        exact h₃
    · obtain ⟨N, hN, hφN, rfl⟩ := (mem_remainders_iff hL hK hφ).mp hY
      exact .inr ⟨M, ⟨N, hN⟩, fun h => hM (h hφ), fun h => hφN (h hφ), rfl, rfl,
        h.2 ⟨N, hN⟩ (hN.neg_mem.mpr hφN)⟩
  have hγ : IsSelection L K γ := by
    refine ⟨fun φ hne => ?_, fun φ hne => ?_, ite_eq_left rfl⟩
    · rw [hγR φ hne]; exact fun X hX => hX.1
    · by_cases hφ : φ ∈ K
      · obtain ⟨M, hM⟩ := hL.worldsOfSet_nonempty (hr.closure (L.neg φ)) fun hb =>
          hL.remainders_nonempty.mp hne (isTheory_Cn.of_not_not (hr.bot_mem_iff.mp hb))
        exact ⟨_, (hbest φ hφ M (M.2.neg_mem.mp (hM (hr.success _)))).mpr hM⟩
      · refine ⟨K, ?_⟩
        rw [hγR φ hne, remainders_eq_singleton hK hφ]
        exact ⟨rfl, fun _ _ => .inl rfl⟩
  refine ⟨γ, R, hγ, htrans, hγR, funext fun φ => ?_⟩
  have hpm := hγ.isBasicContraction hL hK
  by_cases hφ : φ ∈ K
  swap
  · rw [hc.vacuity φ hφ, hpm.vacuity φ hφ]
  by_cases hp : L.Provable φ
  · rw [hc.eq_of_provable hp, hpm.eq_of_provable hp]
  have hne := (hL.remainders_nonempty (K := K)).mpr hp
  rw [← congrFun hc.harper_levi φ]
  apply subset_antisymm
  · intro χ hχ X hX
    obtain ⟨M, hM, hφM, rfl⟩ := (mem_remainders_iff hL hK hφ).mp (hγ.subset φ hne hX)
    exact ⟨hχ.1, (hbest φ hφ ⟨M, hM⟩ hφM).mp hX hχ.2⟩
  · refine fun χ hχ => ⟨hpm.inclusion φ hχ, ?_⟩
    rw [← (hr.closure (L.neg φ)).Cn_eq, ← hL.theoryOf_worldsOfSet]
    intro M hM
    exact (hχ _ ((hbest φ hφ M (M.2.neg_mem.mp (hM (hr.success _)))).mpr hM)).2

/-! ### Full meet contraction -/

/-- Full meet contraction, which intersects all remainders, keeps a belief only if it follows from
`¬φ`. -/
theorem fullMeet_eq (hL : L.Compact) (hK : L.IsTheory K) (hφ : φ ∈ K) (hp : ¬ L.Provable φ) :
    partialMeet L K (fun S => S) φ = K ∩ L.Cn {L.neg φ} := by
  have hne := (hL.remainders_nonempty (K := K)).mpr hp
  ext χ
  constructor
  · intro h
    obtain ⟨X, hX⟩ := hne
    refine ⟨subset_of_mem_remainders hX (h X hX), ?_⟩
    rw [← hL.theoryOf_worldsOfSet]
    intro M hM
    exact (h _ ((mem_remainders_iff hL hK hφ).mpr
      ⟨M.1, M.2, M.2.neg_mem.mp (hM rfl), rfl⟩)).2
  · rintro ⟨hχK, hχ⟩ X hX
    obtain ⟨M, hM, hφM, rfl⟩ := (mem_remainders_iff hL hK hφ).mp hX
    exact ⟨hχK, hM.isTheory.Cn_subset (by simpa using hM.neg_mem.mpr hφM) hχ⟩

/-- Full meet contraction gives up too much. If `φ` contradicts the belief set, then revision by `φ`
through the Levi identity leaves only the consequences of `φ`. -/
theorem levi_fullMeet_eq (hL : L.Compact) (hK : L.IsTheory K) (hφ : L.neg φ ∈ K)
    (hp : ¬ L.Provable (L.neg φ)) : levi L (partialMeet L K fun S => S) φ = L.Cn {φ} := by
  rw [levi, fullMeet_eq hL hK hφ hp]
  refine (expand_subset isTheory_Cn (subset_Cn rfl) fun χ hχ => ?_).antisymm
    (isTheory_expand.Cn_subset (Set.singleton_subset_iff.mpr mem_expand_self))
  exact isTheory_Cn.Cn_subset (Set.singleton_subset_iff.mpr
    (isTheory_Cn.neg_neg_mem.mpr (subset_Cn rfl))) hχ.2

end BeliefRevision
