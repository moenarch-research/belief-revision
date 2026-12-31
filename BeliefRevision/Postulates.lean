/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefRevision.Logic

/-!
# The AGM postulates

A belief set `K` is fixed. A contraction function gives for each formula `φ` a belief set `K ÷ φ` in
which `φ` has been given up. A revision function gives a belief set `K * φ` in which `φ` has been
accepted. The postulates are those of Alchourrón, Gärdenfors and Makinson, in the numbering that
Gärdenfors's book made common: `(K⁻1)`–`(K⁻8)` for contraction, `(K*1)`–`(K*8)` for revision. The
first six of each list are the basic postulates.

* `IsBasicContraction`, `IsContraction`, `IsBasicRevision`, `IsRevision`: the postulates.
* `levi`: the Levi identity `K * φ = (K ÷ ¬φ) + φ`, which turns contraction into revision.
* `harper`: the Harper identity `K ÷ φ = K ∩ (K * ¬φ)`, which turns revision into contraction.
* `contractionEquivRevision`: the two are inverse to each other.
* `IsBasicContraction.mem_expand`: what the recovery postulate means for a single belief.
* `ramsey_triviality`: Gärdenfors's impossibility result for the Ramsey test.

## References

* C. E. Alchourrón, P. Gärdenfors, D. Makinson, *On the logic of theory change: partial meet
  contraction and revision functions*, Journal of Symbolic Logic 50 (1985)
* P. Gärdenfors, *Belief revisions and the Ramsey test for conditionals*, The Philosophical Review
  95 (1986)
* P. Gärdenfors, *Knowledge in Flux*, MIT Press (1988)
-/

@[expose] public section

namespace BeliefRevision

open Logic

variable {F : Type*} (L : Logic F) (K : Set F)

/-- The basic postulates for contraction, `(K⁻1)`–`(K⁻6)`, for the function `φ ↦ K ÷ φ`. -/
structure IsBasicContraction (c : F → Set F) : Prop where
  /-- `(K⁻1)`: the result is a belief set. -/
  closure : ∀ φ, L.IsTheory (c φ)
  /-- `(K⁻2)`: nothing is added. -/
  inclusion : ∀ φ, c φ ⊆ K
  /-- `(K⁻3)`: if `φ` is not believed, nothing changes. -/
  vacuity : ∀ φ, φ ∉ K → c φ = K
  /-- `(K⁻4)`: `φ` is given up, unless it is a theorem of the logic. -/
  success : ∀ φ, ¬ L.Provable φ → φ ∉ c φ
  /-- `(K⁻5)`: adding `φ` again brings all beliefs back. -/
  recovery : ∀ φ, K ⊆ L.expand (c φ) φ
  /-- `(K⁻6)`: equivalent formulas are treated alike. -/
  extensionality : ∀ φ ψ, L.Equivalent φ ψ → c φ = c ψ

/-- All eight postulates for contraction. -/
structure IsContraction (c : F → Set F) : Prop extends IsBasicContraction L K c where
  /-- `(K⁻7)`: what survives giving up `φ`, and also giving up `ψ`, survives giving up `φ ∧ ψ`. -/
  conj_overlap : ∀ φ ψ, c φ ∩ c ψ ⊆ c (L.and φ ψ)
  /-- `(K⁻8)`: if giving up `φ ∧ ψ` loses `φ`, then it keeps no more than giving up `φ`. -/
  conj_inclusion : ∀ φ ψ, φ ∉ c (L.and φ ψ) → c (L.and φ ψ) ⊆ c φ

/-- The basic postulates for revision, `(K*1)`–`(K*6)`, for the function `φ ↦ K * φ`. -/
structure IsBasicRevision (r : F → Set F) : Prop where
  /-- `(K*1)`: the result is a belief set. -/
  closure : ∀ φ, L.IsTheory (r φ)
  /-- `(K*2)`: `φ` is accepted. -/
  success : ∀ φ, φ ∈ r φ
  /-- `(K*3)`: nothing is believed that does not follow from `K` and `φ`. -/
  inclusion : ∀ φ, r φ ⊆ L.expand K φ
  /-- `(K*4)`: if `φ` is compatible with `K`, all of `K` is kept. -/
  vacuity : ∀ φ, L.neg φ ∉ K → L.expand K φ ⊆ r φ
  /-- `(K*5)`: the result is consistent, unless `φ` itself is inconsistent. -/
  consistency : ∀ φ, L.bot ∈ L.Cn (r φ) → L.Provable (L.neg φ)
  /-- `(K*6)`: equivalent formulas are treated alike. -/
  extensionality : ∀ φ ψ, L.Equivalent φ ψ → r φ = r ψ

/-- All eight postulates for revision. -/
structure IsRevision (r : F → Set F) : Prop extends IsBasicRevision L K r where
  /-- `(K*7)`: revising by `φ ∧ ψ` gives nothing beyond revising by `φ` and then adding `ψ`. -/
  superexpansion : ∀ φ ψ, r (L.and φ ψ) ⊆ L.expand (r φ) ψ
  /-- `(K*8)`: if `ψ` is compatible with `K * φ`, it can simply be added. -/
  subexpansion : ∀ φ ψ, L.neg ψ ∉ r φ → L.expand (r φ) ψ ⊆ r (L.and φ ψ)

/-- The Levi identity: to accept `φ`, give up `¬φ`, then add `φ`. -/
def levi (c : F → Set F) (φ : F) : Set F := L.expand (c (L.neg φ)) φ

/-- The Harper identity: keep the beliefs that would survive the acceptance of `¬φ`. -/
def harper (r : F → Set F) (φ : F) : Set F := K ∩ r (L.neg φ)

variable {L K} {c r : F → Set F} {φ ψ χ : F}

/-! ### Consequences of the postulates -/

/-- Giving up a theorem of the logic changes nothing. -/
theorem IsBasicContraction.eq_of_provable (hc : IsBasicContraction L K c) (h : L.Provable φ) :
    c φ = K :=
  (hc.inclusion φ).antisymm ((hc.recovery φ).trans
    (expand_eq_self (hc.closure φ) (h.mem (hc.closure φ))).subset)

/-- `φ` survives its own contraction only if it is a theorem of the logic. -/
theorem IsBasicContraction.mem_iff (hc : IsBasicContraction L K c) :
    φ ∈ c φ ↔ L.Provable φ :=
  ⟨fun h => by_contra fun hn => hc.success φ hn h, fun h => h.mem (hc.closure φ)⟩

/-- Recovery for a single belief: when `φ` is given up, every belief `χ` leaves the trace
`φ → χ`. -/
theorem IsBasicContraction.imp_mem (hc : IsBasicContraction L K c) (φ : F) (h : χ ∈ K) :
    L.imp φ χ ∈ c φ :=
  (hc.closure φ).imp_mem.mpr (hc.recovery φ h)

/-- Recovery: giving up a belief `φ` and adding it again leads back to `K`. -/
theorem IsBasicContraction.expand_eq (hc : IsBasicContraction L K c) (hK : L.IsTheory K)
    (h : φ ∈ K) : L.expand (c φ) φ = K :=
  (expand_subset hK h (hc.inclusion φ)).antisymm (hc.recovery φ)

/-- Recovery brings back more than one may want. After giving up `φ`, all old beliefs `χ` return
with any new information `ψ` that implies `φ`, however little `ψ` has to do with `χ`. -/
theorem IsBasicContraction.mem_expand (hc : IsBasicContraction L K c) (h : χ ∈ K)
    (hψ : L.Provable (L.imp ψ φ)) : χ ∈ L.expand (c φ) ψ :=
  isTheory_expand.mp (subset_expand (hc.imp_mem φ h))
    (isTheory_expand.mp (hψ.mem isTheory_expand) mem_expand_self)

/-- Revising by something compatible with `K` is adding it. -/
theorem IsBasicRevision.eq_expand (hr : IsBasicRevision L K r) (h : L.neg φ ∉ K) :
    r φ = L.expand K φ :=
  (hr.inclusion φ).antisymm (hr.vacuity φ h)

/-- Revising a consistent belief set by one of its members changes nothing. -/
theorem IsBasicRevision.eq_self (hr : IsBasicRevision L K r) (hK : L.IsTheory K)
    (hbot : L.bot ∉ K) (h : φ ∈ K) : r φ = K := by
  rw [hr.eq_expand fun hn => hbot (hK.mp hn h), expand_eq_self hK h]

/-- `K * φ` is inconsistent exactly if `φ` is. -/
theorem IsBasicRevision.bot_mem_iff (hr : IsBasicRevision L K r) :
    L.bot ∈ r φ ↔ L.Provable (L.neg φ) :=
  ⟨fun h => hr.consistency φ (subset_Cn h),
    fun h => (hr.closure φ).mp (h.mem (hr.closure φ)) (hr.success φ)⟩

/-- The two supplementary postulates together: `K * (φ ∧ ψ) = (K * φ) + ψ`, if `ψ` is compatible
with `K * φ`. -/
theorem IsRevision.and_eq (hr : IsRevision L K r) (h : L.neg ψ ∉ r φ) :
    r (L.and φ ψ) = L.expand (r φ) ψ :=
  (hr.superexpansion φ ψ).antisymm (hr.subexpansion φ ψ h)

/-! ### From contraction to revision -/

/-- `¬φ` is equivalent to `¬(φ ∧ ψ) ∧ (φ → ψ)`. -/
theorem equivalent_neg_and (φ ψ : F) :
    L.Equivalent (L.neg φ) (L.and (L.neg (L.and φ ψ)) (L.imp φ ψ)) := by
  refine equivalent_iff.mpr fun X hX => ⟨fun h => hX.and_mem.mpr ⟨?_, ?_⟩, fun h => ?_⟩
  · exact hX.imp_intro fun Y hY hXY ha => hY.mp (hXY h) (hY.and_mem.mp ha).1
  · exact hX.imp_intro fun Y hY hXY hφ => hY.of_neg (hXY h) hφ ψ
  · obtain ⟨h₁, h₂⟩ := hX.and_mem.mp h
    exact hX.imp_intro fun Y hY hXY hφ =>
      hY.mp (hXY h₁) (hY.and_mem.mpr ⟨hφ, hY.mp (hXY h₂) hφ⟩)

/-- The Levi identity turns a function with the postulates `(K⁻1)`–`(K⁻4)` and `(K⁻6)` into a
function with the basic postulates for revision. Recovery is not needed. -/
theorem isBasicRevision_levi (closure : ∀ φ, L.IsTheory (c φ)) (inclusion : ∀ φ, c φ ⊆ K)
    (vacuity : ∀ φ, φ ∉ K → c φ = K) (success : ∀ φ, ¬ L.Provable φ → φ ∉ c φ)
    (extensionality : ∀ φ ψ, L.Equivalent φ ψ → c φ = c ψ) : IsBasicRevision L K (levi L c) where
  closure _ := isTheory_expand
  success _ := mem_expand_self
  inclusion φ := expand_mono (inclusion _)
  vacuity φ h := by rw [levi, vacuity _ h]
  consistency φ h := by
    rw [levi, isTheory_expand.Cn_eq, (closure _).bot_mem_expand] at h
    exact by_contra fun hn => success _ hn h
  extensionality φ ψ h := by rw [levi, levi, extensionality _ _ h.neg, h.expand]

/-- The Levi identity turns a basic contraction into a basic revision. -/
theorem IsBasicContraction.isBasicRevision_levi (hc : IsBasicContraction L K c) :
    IsBasicRevision L K (levi L c) :=
  BeliefRevision.isBasicRevision_levi hc.closure hc.inclusion hc.vacuity hc.success
    hc.extensionality

/-- The Levi identity turns contraction functions into revision functions. -/
theorem IsContraction.isRevision_levi (hc : IsContraction L K c) :
    IsRevision L K (levi L c) where
  toIsBasicRevision := hc.isBasicRevision_levi
  superexpansion φ ψ χ hχ := by
    have h₁ : L.imp (L.and φ ψ) χ ∈ c (L.neg (L.and φ ψ)) := (hc.closure _).imp_mem.mpr hχ
    -- the same implication survives giving up `φ → ψ`, by recovery
    have h₂ : L.imp (L.and φ ψ) χ ∈ c (L.imp φ ψ) :=
      (hc.closure _).imp_intro fun X hX hcX ha => by
        obtain ⟨hφ, hψ⟩ := hX.and_mem.mp ha
        have := hcX (hc.imp_mem (L.imp φ ψ) (hc.inclusion _ h₁))
        exact hX.mp (hX.mp this (hX.imp_intro fun _ _ hY _ => hY hψ)) ha
    have h₃ : L.imp (L.and φ ψ) χ ∈ c (L.neg φ) := by
      rw [hc.extensionality _ _ (equivalent_neg_and φ ψ)]
      exact hc.conj_overlap _ _ ⟨h₁, h₂⟩
    refine isTheory_expand.mp (subset_expand (subset_expand h₃)) ?_
    exact isTheory_expand.and_mem.mpr ⟨subset_expand mem_expand_self, mem_expand_self⟩
  subexpansion φ ψ h := by
    rw [levi, ← expand_and, levi]
    refine expand_mono ?_
    rw [hc.extensionality _ _ (equivalent_neg_and φ ψ)]
    refine hc.conj_inclusion _ _ fun hn => h ?_
    rw [← hc.extensionality _ _ (equivalent_neg_and φ ψ)] at hn
    refine (hc.closure _).imp_mem.mp ((hc.closure _).imp_intro fun X hX hcX hφ => ?_)
    exact hX.imp_intro fun Y hY hXY hψ =>
      hY.mp (hXY (hcX hn)) (hY.and_mem.mpr ⟨hXY hφ, hψ⟩)

/-! ### From revision to contraction -/

/-- The Harper identity turns a basic revision into a basic contraction. -/
theorem IsBasicRevision.isBasicContraction_harper (hr : IsBasicRevision L K r)
    (hK : L.IsTheory K) : IsBasicContraction L K (harper L K r) where
  closure _ := hK.inter (hr.closure _)
  inclusion _ := Set.inter_subset_left
  vacuity φ h := Set.inter_eq_left.mpr <| subset_expand.trans <|
    hr.vacuity _ fun hn => h (hK.of_not_not hn)
  success φ h := fun hφ => h <| isTheory_Cn.of_not_not <|
    hr.consistency _ (subset_Cn ((hr.closure _).mp (hr.success _) hφ.2))
  recovery φ χ hχ := (hK.inter (hr.closure _)).imp_mem.mp
    ⟨hK.imp_intro fun _ _ hX _ => hX hχ,
      (hr.closure _).imp_intro fun _ hX hrX hφ => hX.of_neg (hrX (hr.success _)) hφ _⟩
  extensionality φ ψ h := by rw [harper, harper, hr.extensionality _ _ h.neg]

theorem equivalent_neg_and_neg (φ ψ : F) :
    L.Equivalent (L.neg φ) (L.and (L.neg (L.and φ ψ)) (L.neg φ)) :=
  equivalent_iff.mpr fun _ hX => ⟨fun h => hX.and_mem.mpr
    ⟨hX.imp_intro fun _ hY hXY ha => hY.mp (hXY h) (hY.and_mem.mp ha).1, h⟩,
    fun h => (hX.and_mem.mp h).2⟩

theorem equivalent_and_comm (φ ψ : F) : L.Equivalent (L.and φ ψ) (L.and ψ φ) :=
  equivalent_iff.mpr fun _ hX => by rw [hX.and_mem, hX.and_mem, and_comm]

/-- The Harper identity turns revision functions into contraction functions. -/
theorem IsRevision.isContraction_harper (hr : IsRevision L K r) (hK : L.IsTheory K) :
    IsContraction L K (harper L K r) where
  toIsBasicContraction := hr.isBasicContraction_harper hK
  conj_overlap φ ψ χ hχ := by
    refine ⟨hχ.1.1, ?_⟩
    have key : ∀ φ ψ : F, χ ∈ r (L.neg φ) → L.imp (L.neg φ) χ ∈ r (L.neg (L.and φ ψ)) :=
      fun φ ψ h => by
        rw [hr.extensionality _ _ (equivalent_neg_and_neg φ ψ)] at h
        exact (hr.closure _).imp_mem.mpr (hr.superexpansion _ _ h)
    have h₁ := key φ ψ hχ.1.2
    have h₂ := key ψ φ hχ.2.2
    rw [hr.extensionality _ _ (equivalent_and_comm ψ φ).neg] at h₂
    refine (hr.closure _).by_cases ?_ h₁
    refine (hr.closure _).imp_intro fun X hX hrX hφ => hX.mp (hrX h₂) ?_
    exact hX.imp_intro fun Y hY hXY hψ =>
      hY.mp (hXY (hrX (hr.success _))) (hY.and_mem.mpr ⟨hXY hφ, hψ⟩)
  conj_inclusion φ ψ h := by
    refine fun χ hχ => ⟨hχ.1, ?_⟩
    by_cases hφ : φ ∈ K
    · have : L.neg (L.neg φ) ∉ r (L.neg (L.and φ ψ)) :=
        fun hn => h ⟨hφ, (hr.closure _).of_not_not hn⟩
      rw [hr.extensionality _ _ (equivalent_neg_and_neg φ ψ)]
      exact hr.subexpansion _ _ this (subset_expand hχ.2)
    · exact hr.vacuity _ (fun hn => hφ (hK.of_not_not hn)) (subset_expand hχ.1)

/-! ### The two identities are inverse to each other -/

/-- From contraction to revision and back. This needs recovery. -/
theorem IsBasicContraction.harper_levi (hc : IsBasicContraction L K c) :
    harper L K (levi L c) = c := by
  funext φ
  have h := hc.extensionality _ _ (equivalent_neg_neg φ)
  refine subset_antisymm (fun χ hχ => ?_) fun χ hχ => ⟨hc.inclusion _ hχ, ?_⟩
  · refine (hc.closure φ).by_cases (hc.imp_mem φ hχ.1) ?_
    rw [← h]
    exact (hc.closure _).imp_mem.mpr hχ.2
  · rw [levi, h]
    exact subset_expand hχ

/-- From revision to contraction and back. -/
theorem IsBasicRevision.levi_harper (hr : IsBasicRevision L K r) (hK : L.IsTheory K) :
    levi L (harper L K r) = r := by
  funext φ
  have h := hr.extensionality _ _ (equivalent_neg_neg φ)
  rw [levi, harper, h]
  refine (expand_subset (hr.closure φ) (hr.success φ) Set.inter_subset_right).antisymm
    fun χ hχ => ?_
  exact (hK.inter (hr.closure φ)).imp_mem.mp ⟨hK.imp_mem.mpr (hr.inclusion φ hχ),
    (hr.closure φ).imp_intro fun _ _ hX _ => hX hχ⟩

/-- For a fixed belief set, contraction functions and revision functions correspond one to one,
through the Levi and the Harper identity. -/
@[simps]
def contractionEquivRevision (hK : L.IsTheory K) :
    {c // IsContraction L K c} ≃ {r // IsRevision L K r} where
  toFun c := ⟨levi L c.1, c.2.isRevision_levi⟩
  invFun r := ⟨harper L K r.1, r.2.isContraction_harper hK⟩
  left_inv c := Subtype.ext c.2.harper_levi
  right_inv r := Subtype.ext (r.2.levi_harper hK)

/-- The same for the basic postulates. -/
@[simps]
def basicContractionEquivBasicRevision (hK : L.IsTheory K) :
    {c // IsBasicContraction L K c} ≃ {r // IsBasicRevision L K r} where
  toFun c := ⟨levi L c.1, c.2.isBasicRevision_levi⟩
  invFun r := ⟨harper L K r.1, r.2.isBasicContraction_harper hK⟩
  left_inv c := Subtype.ext c.2.harper_levi
  right_inv r := Subtype.ext (r.2.levi_harper hK)

/-! ### The Ramsey test -/

/-- Gärdenfors's impossibility theorem. Suppose the language has a conditional `φ > ψ` that obeys
the Ramsey test in every belief set of a family `S`: it is believed exactly if `ψ` would be believed
after revision by `φ`. Let `S` be closed under expansion by formulas that are compatible with the
belief set, and let revision satisfy `(K*1)`, `(K*4)` and `(K*5)`. Then no belief set in `S` is
compatible with each of three formulas that are pairwise inconsistent. Gärdenfors has `(K*2)` and
preservation, `K ⊆ K * φ` if `¬φ ∉ K`, in place of `(K*4)`. With `(K*1)` they imply it.

`S` need not contain the inconsistent belief set. If it does, the theorem is easier to prove, but it
then shows less. -/
theorem ramsey_triviality {S : Set (Set F)} {rev : Set F → F → Set F} {cond : F → F → F}
    (theory : ∀ K ∈ S, L.IsTheory K)
    (expansion : ∀ K ∈ S, ∀ φ, L.neg φ ∉ K → L.expand K φ ∈ S)
    (ramsey : ∀ K ∈ S, ∀ φ ψ, cond φ ψ ∈ K ↔ ψ ∈ rev K φ)
    (closure : ∀ K ∈ S, ∀ φ, L.IsTheory (rev K φ))
    (vacuity : ∀ K ∈ S, ∀ φ, L.neg φ ∉ K → L.expand K φ ⊆ rev K φ)
    (consistency : ∀ K ∈ S, ∀ φ, L.bot ∈ rev K φ → L.Provable (L.neg φ))
    (hK : K ∈ S) (hφ : L.neg φ ∉ K) (hψ : L.neg ψ ∉ K) (hχ : L.neg χ ∉ K)
    (hφψ : L.Provable (L.neg (L.and φ ψ))) (hφχ : L.Provable (L.neg (L.and φ χ)))
    (hψχ : L.Provable (L.neg (L.and ψ χ))) : False := by
  have hT := theory K hK
  -- if `θ` is the disjunction of `ψ` and `χ`, then `(K + (φ ∨ ψ)) * θ` contains `ψ`, and by the
  -- Ramsey test so does `(K + φ) * θ`
  have key : ∀ ψ χ θ : F, L.neg ψ ∉ K → L.Provable (L.neg (L.and φ χ)) →
      (∀ X, L.IsTheory X → ψ ∈ X → θ ∈ X) →
      (∀ X, L.IsTheory X → θ ∈ X → L.neg ψ ∈ X → χ ∈ X) →
      ψ ∈ rev (L.expand K φ) θ := by
    intro ψ χ θ hψ h₁ h₂ h₃
    have hS : L.expand K (L.or φ ψ) ∈ S := expansion K hK _ fun hn => hψ <|
      hT.imp_intro fun X hX hKX h => hX.mp (hKX hn) (hX.or_mem_right h)
    have hsub : L.expand K (L.or φ ψ) ⊆ L.expand K φ :=
      expand_subset isTheory_expand (isTheory_expand.or_mem_left mem_expand_self) subset_expand
    refine (ramsey _ (expansion K hK φ hφ) θ ψ).mp (hsub ((ramsey _ hS θ ψ).mpr ?_))
    refine vacuity _ hS _ (fun hn => hψ ?_) ?_
    · exact hT.imp_intro fun X hX hKX h =>
        hX.mp (expand_subset hX (hX.or_mem_right h) hKX hn) (h₂ X hX h)
    · refine isTheory_expand.of_not_not (isTheory_expand.imp_intro fun X hX hsub hn => ?_)
      have hχX := h₃ X hX (hsub mem_expand_self) hn
      have hφX : φ ∈ X := hX.of_not_not <| hX.imp_intro fun Y hY hXY h =>
        hY.mp (hXY hn) (hY.mp (hXY (hsub (subset_expand mem_expand_self))) h)
      exact hX.mp (h₁.mem hX) (hX.and_mem.mpr ⟨hφX, hχX⟩)
  have h₁ := key ψ χ (L.or ψ χ) hψ hφχ (fun _ hX => hX.or_mem_left) fun _ hX => hX.mp
  have h₂ := key χ ψ (L.or ψ χ) hχ hφψ (fun _ hX => hX.or_mem_right) fun X hX h hn =>
    hX.of_not_not (hX.imp_intro fun Y hY hXY h' => hY.mp (hXY hn) (hY.mp (hXY h) h'))
  have hc := closure _ (expansion K hK φ hφ) (L.or ψ χ)
  have := consistency _ (expansion K hK φ hφ) _
    (hc.mp (hψχ.mem hc) (hc.and_mem.mpr ⟨h₁, h₂⟩))
  exact hψ (hT.imp_intro fun X hX _ h => hX.mp (this.mem hX) (hX.or_mem_left h))

end BeliefRevision
