/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import BeliefRevision.Postulates

/-!
# Revision by the most plausible worlds

A total preorder `le` on worlds is read as "at least as plausible as". It is *faithful* to a set `k`
of worlds if the worlds in `k` are exactly the most plausible ones. To revise by `φ`, take the most
plausible worlds in which `φ` is true.

* `grove`: in a compact logic, a function satisfies all eight AGM postulates if and only if it is
  revision by the most plausible worlds of a faithful total preorder on the maximal consistent
  theories, where every satisfiable formula has most plausible worlds. This is the theorem of Grove,
  with an order in place of spheres.
* `grove_spheres`: the same with Grove's systems of spheres.
* `katsunoMendelzon`: for propositional logic with finitely many atoms and belief sets given by a
  single formula, the postulates (R1)–(R6) characterise the operators given by a faithful assignment
  of total preorders on valuations to formulas.

All three rest on a representation theorem for choice functions, `IsChoice.minimals_eq`.

## References

* A. Grove, *Two modellings for theory change*, Journal of Philosophical Logic 17 (1988)
* H. Katsuno, A. O. Mendelzon, *Propositional knowledge base revision and minimal change*,
  Artificial Intelligence 52 (1991)
-/

@[expose] public section

namespace BeliefRevision

open Logic

/-! ### Plausibility orders -/

/-- A total preorder: a transitive relation in which any two elements are comparable. -/
structure IsTotalPreorder {W : Type*} (le : W → W → Prop) : Prop where
  /-- Any two elements are comparable. In particular the relation is reflexive. -/
  total : ∀ a b, le a b ∨ le b a
  /-- The relation is transitive. -/
  trans : ∀ {a b c}, le a b → le b c → le a c

/-- The minimal elements of `A`: those that have no element of `A` strictly below them. -/
def minimals {W : Type*} (le : W → W → Prop) (A : Set W) : Set W :=
  {a ∈ A | ∀ b ∈ A, le b a → le a b}

/-- The order `le` is faithful to `k`: the elements of `k` are below everything, and strictly below
what is not in `k`. If `k` is empty, every order is faithful to it. -/
def Faithful {W : Type*} (k : Set W) (le : W → W → Prop) : Prop :=
  ∀ a ∈ k, ∀ b, le a b ∧ (b ∉ k → ¬ le b a)

section Order

variable {W : Type*} {le : W → W → Prop} {A B k : Set W} {a b : W}

theorem IsTotalPreorder.refl (h : IsTotalPreorder le) (a : W) : le a a := (h.total a a).elim id id

theorem IsTotalPreorder.mem_minimals (h : IsTotalPreorder le) :
    a ∈ minimals le A ↔ a ∈ A ∧ ∀ b ∈ A, le a b :=
  and_congr_right fun _ => forall₂_congr fun b _ =>
    ⟨fun h' => (h.total a b).elim id h', fun h' _ => h'⟩

theorem minimals_subset : minimals le A ⊆ A := fun _ h => h.1

/-- Every nonempty finite set has a minimal element. -/
theorem IsTotalPreorder.minimals_nonempty (h : IsTotalPreorder le) (hA : A.Finite)
    (hne : A.Nonempty) : (minimals le A).Nonempty := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert a s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, h.mem_minimals.mpr ⟨.inl rfl, by rintro _ (rfl | ⟨⟨⟩⟩); exact h.refl _⟩⟩
    obtain ⟨m, hm⟩ := ih hs
    obtain ⟨hms, hm⟩ := h.mem_minimals.mp hm
    rcases h.total a m with ham | ham
    · refine ⟨a, h.mem_minimals.mpr ⟨.inl rfl, ?_⟩⟩
      rintro b (rfl | hb)
      exacts [h.refl _, h.trans ham (hm b hb)]
    · refine ⟨m, h.mem_minimals.mpr ⟨.inr hms, ?_⟩⟩
      rintro b (rfl | hb)
      exacts [ham, hm b hb]

/-- If a minimal element of `A` belongs to `B`, then the minimal elements of `A ∩ B` are the minimal
elements of `A` that belong to `B`. -/
theorem IsTotalPreorder.minimals_inter (h : IsTotalPreorder le)
    (hne : (minimals le A ∩ B).Nonempty) : minimals le (A ∩ B) = minimals le A ∩ B := by
  obtain ⟨m, hm, hmB⟩ := hne
  rw [h.mem_minimals] at hm
  ext a
  rw [Set.mem_inter_iff, h.mem_minimals, h.mem_minimals]
  exact ⟨fun ⟨ha, hle⟩ => ⟨⟨ha.1, fun b hb => h.trans (hle m ⟨hm.1, hmB⟩) (hm.2 b hb)⟩, ha.2⟩,
    fun ⟨ha, haB⟩ => ⟨⟨ha.1, haB⟩, fun b hb => ha.2 b hb.1⟩⟩

theorem minimals_inter_subset : minimals le A ∩ B ⊆ minimals le (A ∩ B) :=
  fun _ ⟨h, hB⟩ => ⟨⟨h.1, hB⟩, fun b hb => h.2 b hb.1⟩

/-- If `A` meets `k`, then its minimal elements for an order faithful to `k` are its elements in
`k`. -/
theorem Faithful.minimals_eq (hf : Faithful k le) (hne : (k ∩ A).Nonempty) :
    minimals le A = k ∩ A := by
  obtain ⟨m, hm, hmA⟩ := hne
  ext a
  refine ⟨fun h => ⟨by_contra fun hk => ?_, h.1⟩, fun h => ⟨h.2, fun b _ _ => (hf a h.1 b).1⟩⟩
  exact (hf m hm a).2 hk (h.2 m hmA (hf m hm a).1)

/-- If `k` is not empty, an order that is faithful to `k` has `k` as its set of minimal
elements. -/
theorem Faithful.minimals_univ (hf : Faithful k le) (hne : k.Nonempty) :
    minimals le Set.univ = k := by
  rw [hf.minimals_eq (by simpa using hne), Set.inter_univ]

/-- For total preorders, being faithful to a nonempty set means having it as the set of minimal
elements. -/
theorem IsTotalPreorder.faithful_iff (h : IsTotalPreorder le) (hne : k.Nonempty) :
    Faithful k le ↔ minimals le Set.univ = k := by
  refine ⟨fun hf => hf.minimals_univ hne, ?_⟩
  rintro rfl a ha b
  rw [h.mem_minimals] at ha
  exact ⟨ha.2 b trivial, fun hb hle => hb <| h.mem_minimals.mpr
    ⟨trivial, fun c hc => h.trans hle (ha.2 c hc)⟩⟩

end Order

/-! ### The representation theorem for choice functions -/

section Choice

variable {W I : Type*}

/-- The sphere around the centre that belongs to `i`: everything chosen from a set that contains
`m i`. -/
def sphere (m c : I → Set W) (i : I) : Set W := {w | ∃ j, m i ⊆ m j ∧ w ∈ c j}

/-- The order given by a choice function: `a` is at least as plausible as `b` if `a` is in every
sphere in which `b` is. -/
def sphereLE (m c : I → Set W) (a b : W) : Prop := ∀ i, b ∈ sphere m c i → a ∈ sphere m c i

/-- The conditions on a choice function `c`. The sets to choose from are `m i`; they are closed
under union and intersection. From a nonempty set something is chosen, and choosing from a smaller
set that still contains something chosen before gives what was chosen before and is still there. -/
structure IsChoice (m c : I → Set W) (join meet : I → I → I) : Prop where
  /-- The sets to choose from are closed under union. -/
  sup : ∀ i j, m (join i j) = m i ∪ m j
  /-- The sets to choose from are closed under intersection. -/
  inf : ∀ i j, m (meet i j) = m i ∩ m j
  /-- What is chosen from a set belongs to it. -/
  subset : ∀ i, c i ⊆ m i
  /-- Something is chosen from every nonempty set. -/
  nonempty : ∀ i, (m i).Nonempty → (c i).Nonempty
  /-- The choice depends on the set only. -/
  congr : ∀ i j, m i = m j → c i = c j
  /-- Arrow's condition. -/
  inter : ∀ i j, (c i ∩ m j).Nonempty → c (meet i j) = c i ∩ m j

variable {m c : I → Set W} {join meet : I → I → I}

/-- If `m i ⊆ m j` and something chosen from `m j` is in `m i`, then these are the elements chosen
from `m i`. -/
theorem IsChoice.eq_inter (h : IsChoice m c join meet) {i j : I} (hij : m i ⊆ m j)
    (hne : (c j ∩ m i).Nonempty) : c i = c j ∩ m i := by
  rw [← h.inter j i hne]
  exact h.congr _ _ (by rw [h.inf, Set.inter_eq_right.mpr hij])

theorem IsChoice.sphere_inter (h : IsChoice m c join meet) (i : I) : sphere m c i ∩ m i = c i := by
  ext w
  refine ⟨fun ⟨⟨j, hij, hw⟩, hi⟩ => ?_, fun hw => ⟨⟨i, subset_rfl, hw⟩, h.subset i hw⟩⟩
  rw [h.eq_inter hij ⟨w, hw, hi⟩]
  exact ⟨hw, hi⟩

theorem IsChoice.sphere_subset (h : IsChoice m c join meet) {i j : I}
    (hne : (c (join i j) ∩ m i).Nonempty) : sphere m c i ⊆ sphere m c j := by
  rintro w ⟨l, hil, hw⟩
  have hl : m l ⊆ m (join l j) := by rw [h.sup]; exact Set.subset_union_left
  have hij : m (join i j) ⊆ m (join l j) := by
    rw [h.sup, h.sup]; exact Set.union_subset_union_left _ hil
  refine ⟨join l j, by rw [h.sup]; exact Set.subset_union_right, ?_⟩
  have : (c (join l j) ∩ m l).Nonempty := by
    by_cases hmeet : (c (join l j) ∩ m (join i j)).Nonempty
    · rw [h.eq_inter hij hmeet] at hne
      obtain ⟨x, hx, hxi⟩ := hne
      exact ⟨x, hx.1, hil hxi⟩
    · obtain ⟨x, hx⟩ := h.nonempty (join l j) ⟨w, hl (h.subset l hw)⟩
      have hxm := h.subset _ hx
      rw [h.sup] at hxm
      refine ⟨x, hx, hxm.resolve_right fun hxj => hmeet ⟨x, hx, ?_⟩⟩
      rw [h.sup]; exact .inr hxj
  rw [h.eq_inter hl this] at hw
  exact hw.1

/-- The spheres are nested. -/
theorem IsChoice.sphere_total (h : IsChoice m c join meet) (i j : I) :
    sphere m c i ⊆ sphere m c j ∨ sphere m c j ⊆ sphere m c i := by
  by_cases hi : (c (join i j) ∩ m i).Nonempty
  · exact .inl (h.sphere_subset hi)
  by_cases hj : (c (join j i) ∩ m j).Nonempty
  · exact .inr (h.sphere_subset hj)
  -- otherwise nothing is chosen from `m i ∪ m j`, so both sets are empty
  have hc : c (join j i) = c (join i j) := h.congr _ _ (by rw [h.sup, h.sup, Set.union_comm])
  rw [hc] at hj
  have hempty : m (join i j) = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := h.nonempty _ (Set.ne_empty_iff_nonempty.mp hne)
    have := h.subset _ hx
    rw [h.sup] at this
    exact this.elim (fun hxi => hi ⟨x, hx, hxi⟩) fun hxj => hj ⟨x, hx, hxj⟩
  rw [h.sup, Set.union_empty_iff] at hempty
  refine .inl ?_
  rintro w ⟨l, -, hw⟩
  exact ⟨l, by rw [hempty.2]; exact Set.empty_subset _, hw⟩

/-- The order given by a choice function is a total preorder. -/
theorem IsChoice.isTotalPreorder (h : IsChoice m c join meet) : IsTotalPreorder (sphereLE m c) where
  total a b := by
    by_contra! hn
    obtain ⟨hab, hba⟩ := hn
    simp only [sphereLE, not_forall] at hab hba
    obtain ⟨i, hbi, hai⟩ := hab
    obtain ⟨j, haj, hbj⟩ := hba
    exact (h.sphere_total i j).elim (fun hs => hbj (hs hbi)) fun hs => hai (hs haj)
  trans hab hbc i hi := hab i (hbc i hi)

/-- The chosen elements are the minimal ones in the order. -/
theorem IsChoice.minimals_eq (h : IsChoice m c join meet) (i : I) :
    minimals (sphereLE m c) (m i) = c i := by
  ext w
  rw [h.isTotalPreorder.mem_minimals]
  constructor
  · rintro ⟨hw, hle⟩
    obtain ⟨x, hx⟩ := h.nonempty i ⟨w, hw⟩
    rw [← h.sphere_inter i]
    exact ⟨hle x (h.subset i hx) i ⟨i, subset_rfl, hx⟩, hw⟩
  · refine fun hw => ⟨h.subset i hw, fun x hx l hxl => ?_⟩
    have hwi : w ∈ sphere m c i := ⟨i, subset_rfl, hw⟩
    by_contra hwl
    -- the sphere of `l` is smaller than that of `i` and still meets `m i`
    have hli : sphere m c l ⊆ sphere m c i :=
      (h.sphere_total l i).resolve_right fun hs => hwl (hs hwi)
    obtain ⟨j, hlj, hxj⟩ := hxl
    have hsub : m (join i l) ⊆ m (join i j) := by
      rw [h.sup, h.sup]; exact Set.union_subset_union_right _ hlj
    have hxi : x ∈ c i := by
      rw [← h.sphere_inter i]; exact ⟨hli ⟨j, hlj, hxj⟩, hx⟩
    have hmem : x ∈ c (join i j) := by
      obtain ⟨y, hy⟩ := h.nonempty (join i j) ⟨x, by rw [h.sup]; exact .inl hx⟩
      have hym := h.subset _ hy
      rw [h.sup] at hym
      rcases hym with hyi | hyj
      · rw [h.eq_inter (by rw [h.sup]; exact Set.subset_union_left) ⟨y, hy, hyi⟩] at hxi
        exact hxi.1
      · rw [h.eq_inter (by rw [h.sup]; exact Set.subset_union_right) ⟨y, hy, hyj⟩] at hxj
        exact hxj.1
    have hxu : x ∈ m (join i l) := by rw [h.sup]; exact .inl hx
    refine hwl (h.sphere_subset ⟨x, ?_, hx⟩ hwi)
    rw [h.eq_inter hsub ⟨x, hmem, hxu⟩]
    exact ⟨hmem, hxu⟩

/-- The order is faithful to what is chosen from the whole space. -/
theorem IsChoice.faithful (h : IsChoice m c join meet) {i : I} (hi : m i = Set.univ) :
    Faithful (c i) (sphereLE m c) := by
  intro a ha b
  rw [← h.minimals_eq i, hi, h.isTotalPreorder.mem_minimals] at ha ⊢
  exact ⟨ha.2 b trivial, fun hb hle =>
    hb ⟨trivial, fun d hd => h.isTotalPreorder.trans hle (ha.2 d hd)⟩⟩

end Choice

/-! ### Grove's theorem -/

section Grove

variable {F : Type*} {L : Logic F} {K : Set F} {r : F → Set F}

/-- Revision by the most plausible worlds satisfies all AGM postulates. -/
theorem isRevision_theoryOf_minimals (hL : L.Compact) (hK : L.IsTheory K)
    {le : L.World → L.World → Prop} (hle : IsTotalPreorder le)
    (hf : Faithful (L.worldsOfSet K) le)
    (hlim : ∀ φ, (L.worldsOf φ).Nonempty → (minimals le (L.worldsOf φ)).Nonempty) :
    IsRevision L K fun φ => L.theoryOf (minimals le (L.worldsOf φ)) := by
  have hexp : ∀ φ, L.expand K φ = L.theoryOf (L.worldsOfSet K ∩ L.worldsOf φ) := fun φ => by
    rw [theoryOf_inter_worldsOf, hL.theoryOf_worldsOfSet, hK.Cn_eq]
  have hmeet : ∀ φ, L.neg φ ∉ K → (L.worldsOfSet K ∩ L.worldsOf φ).Nonempty := fun φ h => by
    obtain ⟨M, hM, hKM, hφ⟩ := hL.exists_isWorld (hK.Cn_eq.symm ▸ h)
    exact ⟨⟨M, hM⟩, hKM, not_not.mp (hM.neg_mem.not.mp hφ)⟩
  refine ⟨⟨fun φ => isTheory_theoryOf _, fun φ w hw => hw.1, fun φ => ?_, fun φ h => ?_,
    fun φ h => ?_, fun φ ψ h => ?_⟩, fun φ ψ => ?_, fun φ ψ h => ?_⟩
  · rw [hexp]
    exact fun ψ hψ w hw => hψ w ⟨hw.2, fun b _ _ => (hf w hw.1 b).1⟩
  · rw [hexp, hf.minimals_eq (hmeet φ h)]
  · by_contra hn
    obtain ⟨w, hw⟩ := hlim φ (hL.worldsOf_nonempty.mpr hn)
    rw [(isTheory_theoryOf _).Cn_eq] at h
    exact w.2.bot_notMem (h w hw)
  · rw [hL.equivalent_iff_worldsOf.mp h]
  · rw [← theoryOf_inter_worldsOf, worldsOf_and]
    exact fun χ hχ w hw => hχ w (minimals_inter_subset hw)
  · have : (minimals le (L.worldsOf φ) ∩ L.worldsOf ψ).Nonempty := by
      by_contra hn
      exact h fun w hw => w.2.neg_mem.mpr fun hψ => hn ⟨w, hw, hψ⟩
    rw [← theoryOf_inter_worldsOf, worldsOf_and, hle.minimals_inter this]

/-- The worlds of the revised belief sets form a choice function. -/
theorem IsRevision.isChoice (hr : IsRevision L K r) (hL : L.Compact) :
    IsChoice L.worldsOf (fun φ => L.worldsOfSet (r φ)) L.or L.and where
  sup _ _ := worldsOf_or
  inf _ _ := worldsOf_and
  subset φ _ hw := hw (hr.success φ)
  nonempty φ h := hL.worldsOfSet_nonempty (hr.closure φ) fun hb =>
    hL.worldsOf_nonempty.mp h (hr.bot_mem_iff.mp hb)
  congr φ ψ h := congrArg L.worldsOfSet (hr.extensionality _ _ (hL.equivalent_iff_worldsOf.mpr h))
  inter φ ψ h := by
    obtain ⟨w, hw, hψ⟩ := h
    rw [hr.and_eq fun hn => w.2.neg_mem.mp (hw hn) hψ, worldsOfSet_expand]

/-- The plausibility order of a revision function: `a` is at least as plausible as `b` if, for every
formula `φ` such that `b` survives revision by some consequence of `φ`, so does `a`. -/
def IsRevision.order (_ : IsRevision L K r) : L.World → L.World → Prop :=
  sphereLE L.worldsOf fun φ => L.worldsOfSet (r φ)

/-- The plausibility order of a revision function is a total preorder. -/
theorem IsRevision.isTotalPreorder_order (hr : IsRevision L K r) (hL : L.Compact) :
    IsTotalPreorder hr.order := (hr.isChoice hL).isTotalPreorder

/-- The most plausible `φ`-worlds are the worlds of `K * φ`. -/
theorem IsRevision.minimals_order (hr : IsRevision L K r) (hL : L.Compact) (φ : F) :
    minimals hr.order (L.worldsOf φ) = L.worldsOfSet (r φ) := (hr.isChoice hL).minimals_eq φ

/-- The plausibility order of a revision function is faithful to the worlds of the theory. -/
theorem IsRevision.faithful_order (hr : IsRevision L K r) (hL : L.Compact) (hK : L.IsTheory K) :
    Faithful (L.worldsOfSet K) hr.order := by
  by_cases hbot : L.bot ∈ K
  · exact fun w hw => absurd (hw hbot) w.2.bot_notMem
  · have h := (hr.isChoice hL).faithful (i := L.top)
      (Set.eq_univ_of_forall fun w => w.2.isTheory.top_mem)
    rwa [hr.eq_self hK hbot hK.top_mem] at h

/-- Grove's theorem: in a compact logic, the functions with all eight AGM postulates are exactly
those that revise by the most plausible worlds of a faithful total preorder, where every satisfiable
formula has most plausible worlds. -/
theorem grove (hL : L.Compact) (hK : L.IsTheory K) :
    IsRevision L K r ↔ ∃ le : L.World → L.World → Prop,
      IsTotalPreorder le ∧ Faithful (L.worldsOfSet K) le ∧
      (∀ φ, (L.worldsOf φ).Nonempty → (minimals le (L.worldsOf φ)).Nonempty) ∧
      ∀ φ, r φ = L.theoryOf (minimals le (L.worldsOf φ)) := by
  constructor
  · refine fun hr => ⟨hr.order, hr.isTotalPreorder_order hL, hr.faithful_order hL hK,
      fun φ h => ?_, fun φ => ?_⟩
    · rw [hr.minimals_order hL]
      exact (hr.isChoice hL).nonempty φ h
    · rw [hr.minimals_order hL, hL.theoryOf_worldsOfSet, (hr.closure φ).Cn_eq]
  · rintro ⟨le, hle, hf, hlim, h⟩
    rw [funext h]
    exact isRevision_theoryOf_minimals hL hK hle hf hlim

/-! ### Systems of spheres -/

variable (L) in
/-- A system of spheres centred on `k`: a chain of sets of worlds with least member `k` and
greatest member the set of all worlds, such that for every satisfiable formula there is a smallest
sphere that contains a world in which it is true. -/
structure IsSphereSystem (S : Set (Set L.World)) (k : Set L.World) : Prop where
  /-- Spheres are nested. -/
  chain : ∀ s ∈ S, ∀ t ∈ S, s ⊆ t ∨ t ⊆ s
  /-- The centre is a sphere. -/
  centre_mem : k ∈ S
  /-- The centre is in every sphere. -/
  centre_subset : ∀ s ∈ S, k ⊆ s
  /-- The set of all worlds is a sphere. -/
  univ_mem : Set.univ ∈ S
  /-- Every satisfiable formula has a smallest sphere that meets it. -/
  limit : ∀ φ, (L.worldsOf φ).Nonempty →
    ∃ s ∈ S, (s ∩ L.worldsOf φ).Nonempty ∧ ∀ t ∈ S, (t ∩ L.worldsOf φ).Nonempty → s ⊆ t

/-- The part of `A` that lies in all spheres that meet `A`. If there is a smallest sphere that meets
`A`, this is its intersection with `A`. -/
def closest {W : Type*} (S : Set (Set W)) (A : Set W) : Set W :=
  {w ∈ A | ∀ s ∈ S, (s ∩ A).Nonempty → w ∈ s}

/-- If `s` is the smallest sphere that meets `A`, then the closest part of `A` is `s ∩ A`. -/
theorem closest_eq {W : Type*} {S : Set (Set W)} {A s : Set W} (hs : s ∈ S) (hne : (s ∩ A).Nonempty)
    (hmin : ∀ t ∈ S, (t ∩ A).Nonempty → s ⊆ t) : closest S A = s ∩ A :=
  Set.ext fun _ => ⟨fun h => ⟨h.2 s hs hne, h.1⟩, fun h => ⟨h.2, fun t ht hn => hmin t ht hn h.1⟩⟩

/-- Grove's theorem with systems of spheres: `K * φ` is the theory of the `φ`-worlds in the smallest
sphere around the worlds of `K` that has any. -/
theorem grove_spheres (hL : L.Compact) (hK : L.IsTheory K) :
    IsRevision L K r ↔ ∃ S : Set (Set L.World), IsSphereSystem L S (L.worldsOfSet K) ∧
      ∀ φ, r φ = L.theoryOf (closest S (L.worldsOf φ)) := by
  rw [grove hL hK]
  constructor
  · rintro ⟨le, hle, hf, hlim, hr⟩
    let S : Set (Set L.World) := {s | s = L.worldsOfSet K ∨ s = Set.univ ∨ ∃ w, s = {v | le v w}}
    have hdown : ∀ s ∈ S, ∀ a b, le a b → b ∈ s → a ∈ s := by
      rintro s (rfl | rfl | ⟨w, rfl⟩) a b hab hb
      · exact by_contra fun ha => (hf b hb a).2 ha hab
      · trivial
      · exact hle.trans hab hb
    have hchain : ∀ s ∈ S, ∀ t ∈ S, s ⊆ t ∨ t ⊆ s := by
      intro s hs t ht
      by_contra! hn
      obtain ⟨⟨a, has, hat⟩, b, hbt, hbs⟩ := hn.imp Set.not_subset.mp Set.not_subset.mp
      exact (hle.total a b).elim (fun h => hat (hdown t ht a b h hbt))
        fun h => hbs (hdown s hs b a h has)
    -- the closest elements of a set that has minimal elements are the minimal elements
    have hclosest : ∀ φ, (L.worldsOf φ).Nonempty →
        ∃ w, {v | le v w} ∩ L.worldsOf φ = minimals le (L.worldsOf φ) ∧
          w ∈ minimals le (L.worldsOf φ) := by
      intro φ hφ
      obtain ⟨w, hw⟩ := hlim φ hφ
      refine ⟨w, Set.ext fun v => ?_, hw⟩
      rw [hle.mem_minimals] at hw ⊢
      exact ⟨fun h => ⟨h.2, fun b hb => hle.trans h.1 (hw.2 b hb)⟩, fun h => ⟨h.2 w hw.1, h.1⟩⟩
    have hsmall : ∀ φ w, w ∈ minimals le (L.worldsOf φ) →
        ∀ t ∈ S, (t ∩ L.worldsOf φ).Nonempty → {v | le v w} ⊆ t := by
      rintro φ w hw t ht ⟨b, hbt, hb⟩ v hv
      exact hdown t ht v b (hle.trans hv ((hle.mem_minimals.mp hw).2 b hb)) hbt
    refine ⟨S, ⟨hchain, .inl rfl, ?_, .inr (.inl rfl), fun φ hφ => ?_⟩, fun φ => ?_⟩
    · rintro s (rfl | rfl | ⟨w, rfl⟩)
      exacts [subset_rfl, Set.subset_univ _, fun a ha => (hf a ha w).1]
    · obtain ⟨w, -, hw⟩ := hclosest φ hφ
      exact ⟨_, .inr (.inr ⟨w, rfl⟩), ⟨w, hle.refl w, hw.1⟩, hsmall φ w hw⟩
    · rw [hr]
      congr 1
      rcases (L.worldsOf φ).eq_empty_or_nonempty with hφ | hφ
      · rw [hφ]; ext; simp [minimals, closest]
      · obtain ⟨w, heq, hw⟩ := hclosest φ hφ
        have hwS : {v | le v w} ∈ S := .inr (.inr ⟨w, rfl⟩)
        rw [closest_eq hwS ⟨w, hle.refl w, hw.1⟩ (hsmall φ w hw), heq]
  · rintro ⟨S, hS, hr⟩
    let le : L.World → L.World → Prop := fun a b => ∀ s ∈ S, b ∈ s → a ∈ s
    have hle : IsTotalPreorder le := by
      refine ⟨fun a b => ?_, fun hab hbc s hs hc => hab s hs (hbc s hs hc)⟩
      by_contra! hn
      simp only [le, not_forall] at hn
      obtain ⟨⟨s, hs, hbs, has⟩, t, ht, hat, hbt⟩ := hn
      exact (hS.chain s hs t ht).elim (fun h => hbt (h hbs)) fun h => has (h hat)
    have hmin : ∀ φ, minimals le (L.worldsOf φ) = closest S (L.worldsOf φ) := fun φ => by
      ext w
      rw [hle.mem_minimals]
      refine and_congr_right fun hw => ⟨fun h s hs ⟨b, hbs, hb⟩ => h b hb s hs hbs, ?_⟩
      exact fun h b hb s hs hbs => h s hs ⟨b, hbs, hb⟩
    refine ⟨le, hle, fun a ha b => ⟨fun s hs _ => hS.centre_subset s hs ha, fun hb hba =>
      hb (hba _ hS.centre_mem ha)⟩, fun φ hφ => ?_, fun φ => by rw [hmin, hr]⟩
    obtain ⟨s, hs, hne, hsmall⟩ := hS.limit φ hφ
    rw [hmin, closest_eq hs hne hsmall]
    exact hne

end Grove

/-! ### The theorem of Katsuno and Mendelzon -/

section KatsunoMendelzon

open Formula

variable {α : Type*}

/-- The postulates (R1)–(R6) of Katsuno and Mendelzon, for an operator that takes a formula `ψ`,
which stands for all that is believed, and new information `μ`, and gives a formula `ψ ∘ μ`. They
are stated in terms of the valuations that make the formulas true. -/
structure IsKMRevision (rev : Formula α → Formula α → Formula α) : Prop where
  /-- (R1): `ψ ∘ μ` implies `μ`. -/
  success : ∀ ψ μ, (rev ψ μ).models ⊆ μ.models
  /-- (R2): if `ψ ∧ μ` is satisfiable, then `ψ ∘ μ` is equivalent to it. -/
  vacuity : ∀ ψ μ, (ψ.models ∩ μ.models).Nonempty → (rev ψ μ).models = ψ.models ∩ μ.models
  /-- (R3): if `μ` is satisfiable, so is `ψ ∘ μ`. -/
  consistency : ∀ ψ μ, μ.models.Nonempty → (rev ψ μ).models.Nonempty
  /-- (R4): the result depends on the meaning of `ψ` and `μ` only. -/
  extensionality : ∀ ψ ψ' μ μ', ψ.models = ψ'.models → μ.models = μ'.models →
    (rev ψ μ).models = (rev ψ' μ').models
  /-- (R5): `(ψ ∘ μ) ∧ φ` implies `ψ ∘ (μ ∧ φ)`. -/
  superexpansion : ∀ ψ μ φ,
    (rev ψ μ).models ∩ φ.models ⊆ (rev ψ ((classical α).and μ φ)).models
  /-- (R6): if `(ψ ∘ μ) ∧ φ` is satisfiable, then `ψ ∘ (μ ∧ φ)` implies it. -/
  subexpansion : ∀ ψ μ φ, ((rev ψ μ).models ∩ φ.models).Nonempty →
    (rev ψ ((classical α).and μ φ)).models ⊆ (rev ψ μ).models ∩ φ.models

theorem Formula.models_and (φ ψ : Formula α) :
    ((classical α).and φ ψ).models = φ.models ∩ ψ.models := by
  ext v
  simp [models, Logic.and, Logic.neg, classical, ofSat, eval]

theorem Formula.models_neg (φ : Formula α) : ((classical α).neg φ).models = φ.modelsᶜ :=
  by
  ext v
  simp [models, Logic.neg, classical, ofSat, eval]

theorem Formula.models_or (φ ψ : Formula α) :
    ((classical α).or φ ψ).models = φ.models ∪ ψ.models := by
  ext v
  simp [models, Logic.or, Logic.neg, classical, ofSat, eval]

/-- With finitely many atoms, every set of valuations is the set of models of a formula. -/
theorem Formula.exists_models_eq [Finite α] (S : Set (α → Bool)) :
    ∃ φ : Formula α, φ.models = S := by
  classical
  have := Fintype.ofFinite α
  -- a conjunction of literals describes a single valuation
  have hlit : ∀ (v : α → Bool) (s : Finset α), ∃ φ : Formula α,
      φ.models = {w | ∀ a ∈ s, w a = v a} := fun v s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨(classical α).neg bot, by rw [models_neg]; ext; simp [models, eval]⟩
    | insert a s _ ih =>
      obtain ⟨φ, hφ⟩ := ih
      have hatom : ∃ ψ : Formula α, ψ.models = {w | w a = v a} := by
        cases hv : v a
        · exact ⟨(classical α).neg (atom a), by rw [models_neg]; ext; simp [models, eval]⟩
        · exact ⟨atom a, by ext; simp [models, eval]⟩
      obtain ⟨ψ, hψ⟩ := hatom
      exact ⟨(classical α).and ψ φ, by rw [models_and, hφ, hψ]; ext; simp⟩
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨bot, by ext; simp [models, eval]⟩
  | @insert v S _ _ ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨ψ, hψ⟩ := hlit v Finset.univ
    refine ⟨(classical α).or ψ φ, ?_⟩
    rw [models_or, hφ, hψ]
    ext w
    simp [funext_iff]

/-- Revision of a formula, seen as an operation on sets of models, is a choice function. -/
theorem IsKMRevision.isChoice {rev : Formula α → Formula α → Formula α} (h : IsKMRevision rev)
    (ψ : Formula α) :
    IsChoice models (fun μ => (rev ψ μ).models) (classical α).or (classical α).and where
  sup := models_or
  inf := models_and
  subset := h.success ψ
  nonempty := h.consistency ψ
  congr μ μ' := h.extensionality ψ ψ μ μ' rfl
  inter μ φ hne := (h.subexpansion ψ μ φ hne).antisymm (h.superexpansion ψ μ φ)

/-- The theorem of Katsuno and Mendelzon. For finitely many atoms, an operator satisfies (R1)–(R6)
if and only if there is a faithful assignment: a total preorder on the valuations for each formula
`ψ`, faithful to the valuations of `ψ` and the same for equivalent formulas, such that the
valuations of `ψ ∘ μ` are the minimal ones of `μ`. -/
theorem katsunoMendelzon [Finite α] {rev : Formula α → Formula α → Formula α} :
    IsKMRevision rev ↔ ∃ le : Formula α → (α → Bool) → (α → Bool) → Prop,
      (∀ ψ, IsTotalPreorder (le ψ)) ∧ (∀ ψ, Faithful ψ.models (le ψ)) ∧
      (∀ ψ ψ', ψ.models = ψ'.models → le ψ = le ψ') ∧
      ∀ ψ μ, (rev ψ μ).models = minimals (le ψ) μ.models := by
  constructor
  · refine fun h => ⟨fun ψ => sphereLE models fun μ => (rev ψ μ).models,
      fun ψ => (h.isChoice ψ).isTotalPreorder, fun ψ => ?_, fun ψ ψ' heq => ?_,
      fun ψ μ => ((h.isChoice ψ).minimals_eq μ).symm⟩
    · have htop : ((classical α).top).models = Set.univ := by
        rw [Logic.top, models_neg]; ext; simp [models, classical, ofSat, eval]
      rcases ψ.models.eq_empty_or_nonempty with hψ | hψ
      · exact fun a ha => absurd (hψ ▸ ha) (Set.notMem_empty a)
      · have := (h.isChoice ψ).faithful htop
        rwa [h.vacuity ψ _ (by rwa [htop, Set.inter_univ]), htop, Set.inter_univ] at this
    · simp only [h.extensionality ψ ψ' _ _ heq rfl]
  · rintro ⟨le, hle, hf, hext, hrev⟩
    refine ⟨fun ψ μ => ?_, fun ψ μ h => ?_, fun ψ μ h => ?_, fun ψ ψ' μ μ' h h' => ?_,
      fun ψ μ φ => ?_, fun ψ μ φ h => ?_⟩
    · rw [hrev]; exact minimals_subset
    · rw [hrev, (hf ψ).minimals_eq h]
    · rw [hrev]; exact (hle ψ).minimals_nonempty (Set.toFinite _) h
    · rw [hrev, hrev, hext ψ ψ' h, h']
    · rw [hrev, hrev, models_and]; exact minimals_inter_subset
    · rw [hrev] at h
      rw [hrev, hrev, models_and, (hle ψ).minimals_inter h]

/-- Every faithful assignment of total preorders is the assignment of some operator with
(R1)–(R6). -/
theorem exists_isKMRevision [Finite α] {le : Formula α → (α → Bool) → (α → Bool) → Prop}
    (hle : ∀ ψ, IsTotalPreorder (le ψ)) (hf : ∀ ψ, Faithful ψ.models (le ψ))
    (hext : ∀ ψ ψ', ψ.models = ψ'.models → le ψ = le ψ') :
    ∃ rev, IsKMRevision rev ∧ ∀ ψ μ, (rev ψ μ).models = minimals (le ψ) μ.models := by
  choose rev hrev using fun ψ μ : Formula α => exists_models_eq (minimals (le ψ) μ.models)
  exact ⟨rev, katsunoMendelzon.mpr ⟨le, hle, hf, hext, hrev⟩, hrev⟩

end KatsunoMendelzon

end BeliefRevision
