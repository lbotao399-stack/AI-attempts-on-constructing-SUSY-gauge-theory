import Mathlib
import TargetReconstruction.Recursion.Bound
import TargetReconstruction.Recursion.Solution

/-!
# Cumulant-to-moment bounds over `Finpartition` from `TargetReconstruction.Recursion.SourceRecursion`

Closed combinatorial and analytic theorems over `Finpartition` that convert connected-part bounds
produced by Step 14 (`TargetReconstruction.Recursion.sourceRecursion`) into depth-uniform bounds on
full moment sums `∑ π : Finpartition I, ∏ J ∈ π.parts, ‖G J‖` (and signed / normed-space /
test-function-weighted cumulant expansions).

## What is proved here
* `card_finpartition_eq_bell`: the number of partitions of `I : Finset ι` equals `bell I.card`.
* `fullMoment`, `normFullMoment`, `weightedFullMoment`, and normed-space triangle bounds
  (`norm_cumulantSum_le`, `norm_cumulantSum_le_one`, `norm_weighted_cumulantSum_le`).
* General partition-product bounds for both scale conventions:
  * `fullMoment_le_of_one_le_M` (matching `SourceRecursion`, where `1 ≤ A.M s` and `e` is additive
    or subadditive across partitions),
  * `fullMoment_le_of_M_le_one` (dual convention `0 < M ≤ 1`, where `e` is superadditive across
    partitions).
* `fullMoment_bound_sourceRecursion`: direct composition with `sourceRecursion`, producing a single
  schedule constant `C` chosen before the depth `N`, block maps `X`, start vectors `start`,
  solution `Y`, label set `I`, and level `s ≤ N`, achieving the sharp exponent `A.e I + ε`
  (no `I.card` loss in the exponent).
* `fullMoment_bound_sourceRecursion_at_zero`: the `s = 0` specialization (`A.M 0 = 1`), giving a
  pure constant independent of `N, X, start, Y`.
* `uniform_moment_bound_of_sourceRecursion`: collapses the Bell/constant prefactor over finite `ι`.
* `sourceRecursion_all_bounds_and_moments`: bundles the `G, Q, v, z` bounds from `sourceRecursion`
  with `normFullMoment` and the nonlinear term bound matching `Maps.product`.
* `fullMoment_bound_of_triangular`: combines `recursionExists` with
  `fullMoment_bound_sourceRecursion`.
* `ScaledGroup`, `Maps.scale`, `Maps.Bounded.scale`, `Maps.Solution.scale`,
  `sourceRecursion_weighted`, `fullMoment_bound_sourceRecursion_weighted`,
  `fullMoment_bound_sourceRecursion_weighted_at_zero`: handles unnormalized multilinear starts
  `‖start J‖ ≤ A.c₀ * ∏ i ∈ J, w i` (`0 < w i`) via exact norm rescaling
  `‖x‖' := (∏ i ∈ J, w i)⁻¹ * ‖x‖`.

## What is NOT proved here
No lattice estimate is proved here. Showing that target lattice block-step maps satisfy
`Maps.Bounded` and that finite-cutoff correlations admit the stated `Finpartition` cumulant
expansion remain open.
-/

set_option autoImplicit false

open Finset
open TargetReconstruction.Recursion

namespace TargetSourceMoments

universe u

/-! ## 1. Bell numbers and basic `Finpartition` identities -/

/-- The `n`-th Bell number, defined as the cardinality of `Finpartition` on `Fin n`. -/
noncomputable def bell (n : ℕ) : ℕ :=
  Fintype.card (Finpartition (Finset.univ : Finset (Fin n)))

/-- Every finite set has at least one partition (`⊥`). -/
lemma one_le_bell (n : ℕ) : 1 ≤ bell n := by
  unfold bell
  exact Fintype.card_pos_iff.mpr ⟨⊥⟩

/-- Image of a subset along an equivalence between two finite sets. -/
private def mapPart {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} (e : I ≃ J) (K : Finset α) : Finset β :=
  (I.attach.filter fun x => x.1 ∈ K).image fun x => (e x).1

private lemma mem_mapPart {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} (e : I ≃ J) {K : Finset α} {y : β} :
    y ∈ mapPart e K ↔ ∃ hy : y ∈ J, (e.symm ⟨y, hy⟩).1 ∈ K := by
  unfold mapPart
  simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨x, hxI, hxK, rfl⟩
    refine ⟨(e ⟨x, hxI⟩).2, ?_⟩
    simpa only [Subtype.coe_eta, Equiv.symm_apply_apply] using hxK
  · rintro ⟨hy, hK⟩
    refine ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, hK, ?_⟩
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

private lemma mapPart_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} (e : I ≃ J) (K : Finset α) :
    mapPart e K ⊆ J := fun _ hy => ((mem_mapPart e).mp hy).1

private lemma mapPart_symm_mapPart {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} (e : I ≃ J) {K : Finset α} (hK : K ⊆ I) :
    mapPart e.symm (mapPart e K) = K := by
  ext x
  rw [mem_mapPart]
  constructor
  · rintro ⟨hx, h⟩
    rw [mem_mapPart] at h
    rcases h with ⟨_, h'⟩
    simpa only [Equiv.symm_symm, Subtype.coe_eta, Equiv.symm_apply_apply] using h'
  · intro hx
    refine ⟨hK hx, ?_⟩
    rw [mem_mapPart]
    refine ⟨(e ⟨x, hK hx⟩).2, ?_⟩
    simpa only [Equiv.symm_symm, Subtype.coe_eta, Equiv.symm_apply_apply] using hx

private lemma mapPart_disjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} (e : I ≃ J) {K₁ K₂ : Finset α}
    (h : Disjoint K₁ K₂) : Disjoint (mapPart e K₁) (mapPart e K₂) := by
  rw [Finset.disjoint_left] at h ⊢
  intro y h1 h2
  rcases (mem_mapPart e).mp h1 with ⟨_, hk1⟩
  rcases (mem_mapPart e).mp h2 with ⟨_, hk2⟩
  exact h hk1 hk2

private lemma mapPart_nonempty {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} (e : I ≃ J) {K : Finset α}
    (hKI : K ⊆ I) (hK : K.Nonempty) : (mapPart e K).Nonempty := by
  obtain ⟨x, hx⟩ := hK
  exact ⟨(e ⟨x, hKI hx⟩).1, (mem_mapPart e).mpr ⟨(e ⟨x, hKI hx⟩).2, by simpa using hx⟩⟩

/-- Transport a `Finpartition` along an equivalence of finite sets. -/
private def mapFinpartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} (e : I ≃ J) (π : Finpartition I) : Finpartition J where
  parts := π.parts.image (mapPart e)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨K₁, hK₁, rfl⟩ := hA
    obtain ⟨K₂, hK₂, rfl⟩ := hB
    have hne : K₁ ≠ K₂ := fun heq => hAB (by rw [heq])
    exact mapPart_disjoint e (π.disjoint hK₁ hK₂ hne)
  sup_parts := by
    ext y
    rw [Finset.mem_sup]
    constructor
    · rintro ⟨B, hB, hy⟩
      rw [Finset.mem_image] at hB
      obtain ⟨K, _, rfl⟩ := hB
      exact mapPart_subset e K hy
    · intro hy
      have hx : (e.symm ⟨y, hy⟩).1 ∈ I := (e.symm ⟨y, hy⟩).2
      obtain ⟨K, hK, hxK⟩ := π.exists_mem hx
      exact ⟨mapPart e K, Finset.mem_image_of_mem _ hK, (mem_mapPart e).mpr ⟨hy, hxK⟩⟩
  bot_notMem := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨K, hK, hbot⟩ := h
    have hne := mapPart_nonempty e (π.le hK) (π.nonempty_of_mem_parts hK)
    rw [hbot] at hne
    exact Finset.not_nonempty_empty hne

/-- Equivalence of `Finpartition` types induced by an equivalence of finite sets. -/
private def finpartitionCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} (e : I ≃ J) : Finpartition I ≃ Finpartition J where
  toFun := mapFinpartition e
  invFun := mapFinpartition e.symm
  left_inv π := by
    ext K
    simp only [mapFinpartition, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨K', hK', rfl⟩, rfl⟩
      simpa only [mapPart_symm_mapPart e (π.le hK')] using hK'
    · intro hK
      exact ⟨mapPart e K, ⟨K, hK, rfl⟩, mapPart_symm_mapPart e (π.le hK)⟩
  right_inv π := by
    ext K
    simp only [mapFinpartition, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨K', hK', rfl⟩, rfl⟩
      have h := mapPart_symm_mapPart e.symm (π.le hK')
      simp only [Equiv.symm_symm] at h
      rwa [h]
    · intro hK
      refine ⟨mapPart e.symm K, ⟨K, hK, rfl⟩, ?_⟩
      have h := mapPart_symm_mapPart e.symm (π.le hK)
      simpa only [Equiv.symm_symm] using h

/-- The cardinality of `Finpartition I` equals `bell I.card`. -/
theorem card_finpartition_eq_bell {ι : Type*} [DecidableEq ι] (I : Finset ι) :
    Fintype.card (Finpartition I) = bell I.card := by
  unfold bell
  let e : I ≃ (Finset.univ : Finset (Fin I.card)) :=
    I.equivFin.trans
      { toFun := fun i => ⟨i, Finset.mem_univ i⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact Fintype.card_congr (finpartitionCongr e)

/-- The number of parts in any partition of `I` is at most `I.card`. -/
lemma finpartition_card_parts_le {ι : Type*} [DecidableEq ι]
    {I : Finset ι} (π : Finpartition I) : #π.parts ≤ I.card := by
  have hsum : I.card = ∑ J ∈ π.parts, J.card := by
    calc
      I.card = #(π.parts.biUnion id) := by rw [π.biUnion_parts]
      _ = ∑ J ∈ π.parts, J.card := Finset.card_biUnion fun J₁ hJ₁ J₂ hJ₂ hne =>
        π.disjoint hJ₁ hJ₂ hne
  rw [hsum]
  calc
    #π.parts = ∑ _ ∈ π.parts, 1 := by simp
    _ ≤ ∑ J ∈ π.parts, J.card := Finset.sum_le_sum fun J hJ =>
      Finset.one_le_card.mpr (π.nonempty_of_mem_parts hJ)

/-- Any partition of a nonempty finite set has at least one part. -/
lemma finpartition_parts_nonempty_of_nonempty {ι : Type*} [DecidableEq ι]
    {I : Finset ι} (hI : I.Nonempty) (π : Finpartition I) : π.parts.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := π.biUnion_parts
  rw [h, Finset.biUnion_empty] at this
  exact hI.ne_empty this.symm

/-- Any product over elements of `I` factors along every `Finpartition I`. -/
lemma finpartition_prod_prod_eq {ι : Type*} [DecidableEq ι]
    {β : Type*} [CommMonoid β] {I : Finset ι} (π : Finpartition I) (w : ι → β) :
    ∏ J ∈ π.parts, ∏ i ∈ J, w i = ∏ i ∈ I, w i := by
  rw [← Finset.prod_biUnion]
  · change ∏ i ∈ π.parts.biUnion id, w i = ∏ i ∈ I, w i
    rw [π.biUnion_parts]
  · intro J₁ hJ₁ J₂ hJ₂ hne
    exact π.disjoint hJ₁ hJ₂ hne

/-- Any sum over elements of `I` splits along every `Finpartition I`. -/
lemma finpartition_sum_sum_eq {ι : Type*} [DecidableEq ι]
    {β : Type*} [AddCommMonoid β] {I : Finset ι} (π : Finpartition I) (f : ι → β) :
    ∑ J ∈ π.parts, ∑ i ∈ J, f i = ∑ i ∈ I, f i := by
  rw [← Finset.sum_biUnion]
  · change ∑ i ∈ π.parts.biUnion id, f i = ∑ i ∈ I, f i
    rw [π.biUnion_parts]
  · intro J₁ hJ₁ J₂ hJ₂ hne
    exact π.disjoint hJ₁ hJ₂ hne

/-- The recursion exponent `A.e` is strictly additive across every `Finpartition`. -/
lemma finpartition_sum_e_eq {ι : Type} [DecidableEq ι]
    (A : Schedule ι) {I : Finset ι} (π : Finpartition I) :
    ∑ J ∈ π.parts, A.e J = A.e I := by
  unfold Schedule.e
  exact finpartition_sum_sum_eq π (fun i => A.Δ i - 4)

/-! ## 2. Full moment sums and normed-space cumulant triangle bounds -/

/-- Full moment sum generated by scalar connected parts `g`. -/
noncomputable def fullMoment {ι : Type*} [DecidableEq ι]
    (g : Finset ι → ℝ) (I : Finset ι) : ℝ :=
  ∑ π : Finpartition I, ∏ J ∈ π.parts, g J

/-- Full moment sum generated by norms of connected vectors `G`. -/
noncomputable def normFullMoment {ι : Type*} [DecidableEq ι]
    {E : Finset ι → Type*} [∀ J, SeminormedAddCommGroup (E J)]
    (G : ∀ J, E J) (I : Finset ι) : ℝ :=
  fullMoment (fun J => ‖G J‖) I

/-- Full moment sum weighted by factor seminorms `w : ι → ℝ`. -/
noncomputable def weightedFullMoment {ι : Type*} [DecidableEq ι]
    {E : Finset ι → Type*} [∀ J, SeminormedAddCommGroup (E J)]
    (G : ∀ J, E J) (w : ι → ℝ) (I : Finset ι) : ℝ :=
  ∑ π : Finpartition I, ∏ J ∈ π.parts, (‖G J‖ * ∏ i ∈ J, w i)

lemma fullMoment_nonneg {ι : Type*} [DecidableEq ι]
    {g : Finset ι → ℝ} {I : Finset ι}
    (hg : ∀ J : Finset ι, J.Nonempty → J ⊆ I → 0 ≤ g J) :
    0 ≤ fullMoment g I :=
  Finset.sum_nonneg fun π _ => Finset.prod_nonneg fun J hJ =>
    hg J (π.nonempty_of_mem_parts hJ) (π.le hJ)

lemma normFullMoment_nonneg {ι : Type*} [DecidableEq ι]
    {E : Finset ι → Type*} [∀ J, SeminormedAddCommGroup (E J)]
    (G : ∀ J, E J) (I : Finset ι) :
    0 ≤ normFullMoment G I :=
  fullMoment_nonneg fun _ _ _ => norm_nonneg _

/-- Factor weights `w` pull completely out of the `Finpartition` sum. -/
theorem weightedFullMoment_eq {ι : Type*} [DecidableEq ι]
    {E : Finset ι → Type*} [∀ J, SeminormedAddCommGroup (E J)]
    (G : ∀ J, E J) (w : ι → ℝ) (I : Finset ι) :
    weightedFullMoment G w I = normFullMoment G I * ∏ i ∈ I, w i := by
  unfold weightedFullMoment normFullMoment fullMoment
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.prod_mul_distrib, finpartition_prod_prod_eq π w]

/-- Normed-space triangle bound for a cumulant/partition expansion with prefactor `B`. -/
theorem norm_cumulantSum_le {ι : Type*} [DecidableEq ι]
    {E : Finset ι → Type*} [∀ J, SeminormedAddCommGroup (E J)]
    {F : Type*} [SeminormedAddCommGroup F]
    {I : Finset ι} (G : ∀ J, E J) (B : ℝ) (f : Finpartition I → F)
    (hf : ∀ π : Finpartition I, ‖f π‖ ≤ B * ∏ J ∈ π.parts, ‖G J‖) :
    ‖∑ π : Finpartition I, f π‖ ≤ B * normFullMoment G I := by
  calc
    ‖∑ π : Finpartition I, f π‖ ≤ ∑ π : Finpartition I, ‖f π‖ := norm_sum_le _ _
    _ ≤ ∑ π : Finpartition I, B * ∏ J ∈ π.parts, ‖G J‖ :=
      Finset.sum_le_sum fun π _ => hf π
    _ = B * normFullMoment G I := by
      unfold normFullMoment fullMoment
      rw [← Finset.mul_sum]

/-- Unweighted (`B = 1`) normed-space triangle bound. -/
theorem norm_cumulantSum_le_one {ι : Type*} [DecidableEq ι]
    {E : Finset ι → Type*} [∀ J, SeminormedAddCommGroup (E J)]
    {F : Type*} [SeminormedAddCommGroup F]
    {I : Finset ι} (G : ∀ J, E J) (f : Finpartition I → F)
    (hf : ∀ π : Finpartition I, ‖f π‖ ≤ ∏ J ∈ π.parts, ‖G J‖) :
    ‖∑ π : Finpartition I, f π‖ ≤ normFullMoment G I := by
  simpa only [one_mul] using norm_cumulantSum_le G 1 f (fun π => by simpa only [one_mul] using hf π)

/-- Weighted normed-space triangle bound: factor weights `w` pull outside the moment sum. -/
theorem norm_weighted_cumulantSum_le {ι : Type*} [DecidableEq ι]
    {E : Finset ι → Type*} [∀ J, SeminormedAddCommGroup (E J)]
    {F : Type*} [SeminormedAddCommGroup F]
    {I : Finset ι} (G : ∀ J, E J) (w : ι → ℝ) (B : ℝ) (f : Finpartition I → F)
    (hf : ∀ π : Finpartition I, ‖f π‖ ≤ B * ∏ J ∈ π.parts, (‖G J‖ * ∏ i ∈ J, w i)) :
    ‖∑ π : Finpartition I, f π‖ ≤ B * normFullMoment G I * ∏ i ∈ I, w i := by
  calc
    ‖∑ π : Finpartition I, f π‖ ≤ ∑ π : Finpartition I, ‖f π‖ := norm_sum_le _ _
    _ ≤ ∑ π : Finpartition I, B * ∏ J ∈ π.parts, (‖G J‖ * ∏ i ∈ J, w i) :=
      Finset.sum_le_sum fun π _ => hf π
    _ = B * weightedFullMoment G w I := by
      unfold weightedFullMoment
      rw [← Finset.mul_sum]
    _ = B * normFullMoment G I * ∏ i ∈ I, w i := by
      rw [weightedFullMoment_eq, mul_assoc]

/-! ## 3. General partition-product bounds (both `1 ≤ M` and `0 < M ≤ 1`) -/

/-- Exact product bound over a single partition `π` when `1 ≤ M`. -/
lemma prod_le_of_one_le_M {ι : Type*} [DecidableEq ι]
    {I : Finset ι} (π : Finpartition I) {g e : Finset ι → ℝ} {C M δ : ℝ}
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (he : ∑ J ∈ π.parts, e J ≤ e I)
    (hg : ∀ J : Finset ι, J.Nonempty → J ⊆ I → 0 ≤ g J ∧ g J ≤ C * M ^ (e J + δ)) :
    ∏ J ∈ π.parts, g J ≤ (max 1 C) ^ I.card * M ^ (e I + (I.card : ℝ) * δ) := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hcard : (#π.parts : ℝ) ≤ (I.card : ℝ) := by
    exact_mod_cast finpartition_card_parts_le π
  calc
    ∏ J ∈ π.parts, g J
        ≤ ∏ J ∈ π.parts, (C * M ^ (e J + δ)) :=
      Finset.prod_le_prod
        (fun J hJ => (hg J (π.nonempty_of_mem_parts hJ) (π.le hJ)).1)
        (fun J hJ => (hg J (π.nonempty_of_mem_parts hJ) (π.le hJ)).2)
    _ = C ^ #π.parts * ∏ J ∈ π.parts, M ^ (e J + δ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = C ^ #π.parts * M ^ (∑ J ∈ π.parts, (e J + δ)) := by
      rw [← Real.rpow_sum_of_pos hMpos]
    _ = C ^ #π.parts * M ^ ((∑ J ∈ π.parts, e J) + (#π.parts : ℝ) * δ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (max 1 C) ^ I.card * M ^ (e I + (I.card : ℝ) * δ) := by
      apply mul_le_mul
      · calc
          C ^ #π.parts ≤ (max 1 C) ^ #π.parts :=
            pow_le_pow_left₀ hC (le_max_right 1 C) _
          _ ≤ (max 1 C) ^ I.card :=
            pow_le_pow_right₀ (le_max_left 1 C) (finpartition_card_parts_le π)
      · apply Real.rpow_le_rpow_of_exponent_le hM
        exact add_le_add he (mul_le_mul_of_nonneg_right hcard hδ)
      · exact (Real.rpow_pos_of_pos hMpos _).le
      · exact pow_nonneg (zero_le_one.trans (le_max_left 1 C)) _

/-- Full-moment bound for `1 ≤ M` (matching `SourceRecursion`), with subadditive/additive `e`. -/
theorem fullMoment_le_of_one_le_M {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {g e : Finset ι → ℝ} {C M δ : ℝ}
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (he : ∀ π : Finpartition I, ∑ J ∈ π.parts, e J ≤ e I)
    (hg : ∀ J : Finset ι, J.Nonempty → J ⊆ I → 0 ≤ g J ∧ g J ≤ C * M ^ (e J + δ)) :
    fullMoment g I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * M ^ (e I + (I.card : ℝ) * δ) := by
  unfold fullMoment
  calc
    ∑ π : Finpartition I, ∏ J ∈ π.parts, g J
        ≤ ∑ _ : Finpartition I, (max 1 C) ^ I.card * M ^ (e I + (I.card : ℝ) * δ) :=
      Finset.sum_le_sum fun π _ => prod_le_of_one_le_M π hC hM hδ (he π) hg
    _ = (Fintype.card (Finpartition I) : ℝ) *
          ((max 1 C) ^ I.card * M ^ (e I + (I.card : ℝ) * δ)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (bell I.card : ℝ) * (max 1 C) ^ I.card * M ^ (e I + (I.card : ℝ) * δ) := by
      rw [card_finpartition_eq_bell, mul_assoc]

/-- Dual full-moment bound for `0 < M ≤ 1`, with superadditive `e`. -/
theorem fullMoment_le_of_M_le_one {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {g e : Finset ι → ℝ} {C M δ : ℝ}
    (hC : 0 ≤ C) (hMpos : 0 < M) (hM1 : M ≤ 1) (hδ : 0 ≤ δ)
    (he : ∀ π : Finpartition I, e I ≤ ∑ J ∈ π.parts, e J)
    (hg : ∀ J : Finset ι, J.Nonempty → J ⊆ I → 0 ≤ g J ∧ g J ≤ C * M ^ (e J + δ)) :
    fullMoment g I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * M ^ (e I) := by
  unfold fullMoment
  calc
    ∑ π : Finpartition I, ∏ J ∈ π.parts, g J
        ≤ ∑ _ : Finpartition I, (max 1 C) ^ I.card * M ^ (e I) := by
      refine Finset.sum_le_sum fun π _ => ?_
      calc
        ∏ J ∈ π.parts, g J
            ≤ ∏ J ∈ π.parts, (C * M ^ (e J + δ)) :=
          Finset.prod_le_prod
            (fun J hJ => (hg J (π.nonempty_of_mem_parts hJ) (π.le hJ)).1)
            (fun J hJ => (hg J (π.nonempty_of_mem_parts hJ) (π.le hJ)).2)
        _ = C ^ #π.parts * M ^ ((∑ J ∈ π.parts, e J) + (#π.parts : ℝ) * δ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.rpow_sum_of_pos hMpos,
            Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (max 1 C) ^ I.card * M ^ (e I) := by
          apply mul_le_mul
          · exact (pow_le_pow_left₀ hC (le_max_right 1 C) _).trans
              (pow_le_pow_right₀ (le_max_left 1 C) (finpartition_card_parts_le π))
          · apply Real.rpow_le_rpow_of_exponent_ge hMpos hM1
            linarith [he π, mul_nonneg (Nat.cast_nonneg #π.parts) hδ]
          · exact (Real.rpow_pos_of_pos hMpos _).le
          · exact pow_nonneg (zero_le_one.trans (le_max_left 1 C)) _
    _ = (Fintype.card (Finpartition I) : ℝ) * ((max 1 C) ^ I.card * M ^ (e I)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (bell I.card : ℝ) * (max 1 C) ^ I.card * M ^ (e I) := by
      rw [card_finpartition_eq_bell, mul_assoc]

/-! ## 4. Direct composition with `TargetReconstruction.Recursion.sourceRecursion` -/

lemma schedule_one_le_M {ι : Type} (A : Schedule ι) (hA : A.Admissible) (s : ℕ) :
    1 ≤ A.M s :=
  Finset.one_le_prod fun _ _ => hA.one_le_L _

lemma schedule_pos_M {ι : Type} (A : Schedule ι) (hA : A.Admissible) (s : ℕ) :
    0 < A.M s :=
  zero_lt_one.trans_le (schedule_one_le_M A hA s)

lemma schedule_M_zero {ι : Type} (A : Schedule ι) : A.M 0 = 1 := by
  simp [Schedule.M]

/-- Full-moment bound for a schedule `A`, keeping exact exponent `A.e I + ε` when `I.card * δ ≤ ε`. -/
theorem fullMoment_le_of_schedule_bound {ι : Type} [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    {I : Finset ι} {g : Finset ι → ℝ} {s : ℕ} {C δ ε : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδε : (I.card : ℝ) * δ ≤ ε)
    (hg : ∀ J : Finset ι, J.Nonempty → J ⊆ I → 0 ≤ g J ∧ g J ≤ C * A.M s ^ (A.e J + δ)) :
    fullMoment g I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) := by
  have hM := schedule_one_le_M A hA s
  have h1 := fullMoment_le_of_one_le_M hC hM hδ
    (fun π => (finpartition_sum_e_eq A π).le) hg
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_left
  · exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left 1 C)) _)

/-- Nonlinear partition-sum bound matching the right-hand side of `Maps.product`. -/
theorem nonlinear_bound_of_schedule_bound {ι : Type} [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    {I : Finset ι} {g : Finset ι → ℝ} {s : ℕ} {C δ ε : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδε : (I.card : ℝ) * δ ≤ ε)
    (hg : ∀ J : Finset ι, J.Nonempty → J ⊆ I → 0 ≤ g J ∧ g J ≤ C * A.M (s + 1) ^ (A.e J + δ)) :
    ∑ π : Finpartition I with 2 ≤ #π.parts, A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, g J ≤
      A.p s ^ I.card * (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M (s + 1) ^ (A.e I + ε) := by
  have hp1 : 1 ≤ A.p s := hA.one_le_p s
  have hp0 : 0 ≤ A.p s := zero_le_one.trans hp1
  have hM := schedule_one_le_M A hA (s + 1)
  have hstep :
      ∑ π : Finpartition I with 2 ≤ #π.parts, A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, g J ≤
        A.p s ^ I.card * fullMoment g I := by
    unfold fullMoment
    rw [Finset.mul_sum]
    calc
      ∑ π : Finpartition I with 2 ≤ #π.parts, A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, g J
          ≤ ∑ π : Finpartition I with 2 ≤ #π.parts, A.p s ^ I.card * ∏ J ∈ π.parts, g J := by
        refine Finset.sum_le_sum fun π _ => ?_
        apply mul_le_mul_of_nonneg_right
        · exact pow_le_pow_right₀ hp1 ((Nat.sub_le #π.parts 1).trans (finpartition_card_parts_le π))
        · exact Finset.prod_nonneg fun J hJ => (hg J (π.nonempty_of_mem_parts hJ) (π.le hJ)).1
      _ ≤ ∑ π : Finpartition I, A.p s ^ I.card * ∏ J ∈ π.parts, g J :=
        Finset.sum_le_univ_sum_of_nonneg fun π =>
          mul_nonneg (pow_nonneg hp0 _)
            (Finset.prod_nonneg fun J hJ => (hg J (π.nonempty_of_mem_parts hJ) (π.le hJ)).1)
  calc
    ∑ π : Finpartition I with 2 ≤ #π.parts, A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, g J
        ≤ A.p s ^ I.card * fullMoment g I := hstep
    _ ≤ A.p s ^ I.card * ((bell I.card : ℝ) * (max 1 C) ^ I.card * A.M (s + 1) ^ (A.e I + ε)) :=
      mul_le_mul_of_nonneg_left (fullMoment_le_of_schedule_bound A hA hC hδ hδε hg) (pow_nonneg hp0 _)
    _ = A.p s ^ I.card * (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M (s + 1) ^ (A.e I + ε) := by
      ring

/-- **Depth-uniform full-moment bound directly from `TargetReconstruction.Recursion.sourceRecursion`.**
A single constant `C ≥ 0` is chosen before the depth `N`, the block maps `X`, the start vectors
`start`, the solution `Y`, the label set `I`, and the level `s ≤ N`. The exponent is the sharp
`A.e I + ε` with no `I.card` blowup. -/
theorem fullMoment_bound_sourceRecursion
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J), (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀) →
      ∀ (Y : X.Solution A N start) (I : Finset ι) (s : ℕ), s ≤ N →
        normFullMoment (Y.G s) I ≤
          (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) := by
  let denom : ℝ := max 1 (Fintype.card ι : ℝ)
  have hdenom1 : 1 ≤ denom := le_max_left _ _
  have hdenom_pos : 0 < denom := zero_lt_one.trans_le hdenom1
  let δ : ℝ := ε / denom
  have hδ0 : 0 < δ := div_pos hε0 hdenom_pos
  have hδ1 : δ ≤ 1 / 10 := (div_le_self hε0.le hdenom1).trans hε1
  obtain ⟨C₀, hC₀⟩ := sourceRecursion.{u} ι A hA δ hδ0 hδ1
  let C : ℝ := max C₀ 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro N X href hX start hsmall Y I s hs
  have hcard : (I.card : ℝ) ≤ denom := by
    calc
      (I.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Finset.card_le_univ I
      _ ≤ denom := le_max_right _ _
  have hδε : (I.card : ℝ) * δ ≤ ε := by
    calc
      (I.card : ℝ) * (ε / denom) ≤ denom * (ε / denom) :=
        mul_le_mul_of_nonneg_right hcard hδ0.le
      _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'
  refine fullMoment_le_of_schedule_bound A hA (le_max_right _ _) hδ0.le hδε ?_
  intro J hJ _
  refine ⟨norm_nonneg _, ?_⟩
  have hb := (hC₀ N X href hX start hsmall Y J hJ s hs).1
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_pos_of_pos (schedule_pos_M A hA s) _).le)

/-- `s = 0` specialization: `A.M 0 = 1`, giving a pure constant independent of `N, X, start, Y`. -/
theorem fullMoment_bound_sourceRecursion_at_zero
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J), (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀) →
      ∀ (Y : X.Solution A N start) (I : Finset ι),
        normFullMoment (Y.G 0) I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card := by
  obtain ⟨C, hC, hb⟩ := fullMoment_bound_sourceRecursion.{u} ι A hA ε hε0 hε1
  refine ⟨C, hC, fun N X href hX start hsmall Y I => ?_⟩
  have h := hb N X href hX start hsmall Y I 0 (Nat.zero_le N)
  rw [schedule_M_zero, Real.one_rpow, mul_one] at h
  exact h

/-- Uniform-over-subsets version collapsing `(bell I.card : ℝ) * (max 1 C) ^ I.card` into a single
constant `K ≥ 0` depending only on `(ι, A, ε)`. -/
theorem uniform_moment_bound_of_sourceRecursion
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J), (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀) →
      ∀ (Y : X.Solution A N start) (I : Finset ι) (s : ℕ), s ≤ N →
        normFullMoment (Y.G s) I ≤ K * A.M s ^ (A.e I + ε) := by
  obtain ⟨C, _, hb⟩ := fullMoment_bound_sourceRecursion.{u} ι A hA ε hε0 hε1
  let B : Finset ι → ℝ := fun I => (bell I.card : ℝ) * (max 1 C) ^ I.card
  let K : ℝ := (Finset.univ : Finset (Finset ι)).sup' ⟨∅, Finset.mem_univ ∅⟩ B
  have hK0 : 0 ≤ K := by
    have h0 : 0 ≤ B ∅ := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left 1 C)) _)
    exact h0.trans (Finset.le_sup' B (Finset.mem_univ ∅))
  refine ⟨K, hK0, fun N X href hX start hsmall Y I s hs => ?_⟩
  refine (hb N X href hX start hsmall Y I s hs).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' B (Finset.mem_univ I))
    (Real.rpow_pos_of_pos (schedule_pos_M A hA s) _).le

/-- Bundled Step 14 estimate: single constant `C ≥ 0` giving all four families `G, Q, v, z`,
the full-moment `Finpartition` bound, and the nonlinear term bound matching `Maps.product`. -/
theorem sourceRecursion_all_bounds_and_moments
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J), (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀) →
      ∀ (Y : X.Solution A N start) (I : Finset ι) (s : ℕ), s ≤ N →
        (I.Nonempty →
          ‖Y.G s I‖ ≤ C * A.M s ^ (A.e I + ε) ∧
          (A.r I ≤ s → ‖Y.Q s I‖ ≤ C * A.M s ^ (A.e I + ε) ∧
            ‖Y.v s I‖ ≤ C * A.M s ^ (A.e I + ε)) ∧
          (A.r I ≤ s → s < N → ‖Y.z s I‖ ≤ C * A.M s ^ (A.e I + ε))) ∧
        normFullMoment (Y.G s) I ≤
          (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) ∧
        (s < N →
          ∑ π : Finpartition I with 2 ≤ #π.parts, A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, ‖Y.G (s + 1) J‖ ≤
            A.p s ^ I.card * (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M (s + 1) ^ (A.e I + ε)) := by
  let denom : ℝ := max 1 (Fintype.card ι : ℝ)
  have hdenom1 : 1 ≤ denom := le_max_left _ _
  have hdenom_pos : 0 < denom := zero_lt_one.trans_le hdenom1
  let δ : ℝ := ε / denom
  have hδ0 : 0 < δ := div_pos hε0 hdenom_pos
  have hδ1 : δ ≤ 1 / 10 := (div_le_self hε0.le hdenom1).trans hε1
  obtain ⟨C₀, hC₀⟩ := sourceRecursion.{u} ι A hA δ hδ0 hδ1
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hδε_le : δ ≤ ε := div_le_self hε0.le hdenom1
  refine ⟨C, hC0, fun N X href hX start hsmall Y I s hs => ?_⟩
  have hcard : (I.card : ℝ) ≤ denom := by
    calc
      (I.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Finset.card_le_univ I
      _ ≤ denom := le_max_right _ _
  have hδε : (I.card : ℝ) * δ ≤ ε := by
    calc
      (I.card : ℝ) * (ε / denom) ≤ denom * (ε / denom) :=
        mul_le_mul_of_nonneg_right hcard hδ0.le
      _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'
  have hraise : ∀ (J : Finset ι) (t : ℕ) {x : ℝ},
      x ≤ C₀ * A.M t ^ (A.e J + δ) → x ≤ C * A.M t ^ (A.e J + ε) := fun J t _ hx => by
    have h1 := hx.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
      (Real.rpow_pos_of_pos (schedule_pos_M A hA t) _).le)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (schedule_one_le_M A hA t) (by linarith)) hC0)
  refine ⟨?_, ?_, ?_⟩
  · intro hI
    obtain ⟨hG, hQV, hZ⟩ := hC₀ N X href hX start hsmall Y I hI s hs
    exact ⟨hraise I s hG, fun hr => ⟨hraise I s (hQV hr).1, hraise I s (hQV hr).2⟩,
      fun hr ht => hraise I s (hZ hr ht)⟩
  · refine fullMoment_le_of_schedule_bound A hA hC0 hδ0.le hδε ?_
    intro J hJ _
    exact ⟨norm_nonneg _, (hC₀ N X href hX start hsmall Y J hJ s hs).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
        (Real.rpow_pos_of_pos (schedule_pos_M A hA s) _).le)⟩
  · intro hlt
    refine nonlinear_bound_of_schedule_bound A hA hC0 hδ0.le hδε ?_
    intro J hJ _
    exact ⟨norm_nonneg _, (hC₀ N X href hX start hsmall Y J hJ (s + 1) hlt).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
        (Real.rpow_pos_of_pos (schedule_pos_M A hA (s + 1)) _).le)⟩

/-- Combines `recursionExists` with `fullMoment_bound_sourceRecursion`: any triangular, bounded
block-step family admits a solution satisfying the depth-uniform full-moment bound. -/
theorem fullMoment_bound_of_triangular
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) →
      X.Triangular → X.Bounded A N →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J), (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀) →
      ∃ Y : X.Solution A N start,
        (∀ I : Finset ι, I.Nonempty →
          (∀ s, s < N → Y.G s I = X.T s I (Y.G (s + 1) I) + X.P s I (Y.G (s + 1))) ∧
          Y.G N I = X.D N I (Y.v N I)) ∧
        ∀ (I : Finset ι) (s : ℕ), s ≤ N →
          normFullMoment (Y.G s) I ≤
            (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) := by
  obtain ⟨C, hC, hb⟩ := fullMoment_bound_sourceRecursion.{u} ι A hA ε hε0 hε1
  refine ⟨C, hC, fun N X href htri hX start hsmall => ?_⟩
  obtain ⟨Y⟩ := recursionExists.{u} ι A X N href htri start
  exact ⟨Y, exactStep.{u} ι A X N href hX start Y, hb N X href hX start hsmall Y⟩

/-! ## 5. Exact norm rescaling for unnormalized multilinear start vectors -/

/-- Wrapper equipping an additive group `α` with the rescaled seminorm `‖x‖' := r * ‖x‖` (`r ≥ 0`). -/
structure ScaledGroup (α : Type u) (r : ℝ) : Type u where
  val : α

namespace ScaledGroup

variable {α β : Type u} {r : ℝ}

instance [AddCommGroup α] : AddCommGroup (ScaledGroup α r) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg mk (add_assoc ..)
  zero_add a := by cases a; exact congrArg mk (zero_add ..)
  add_zero a := by cases a; exact congrArg mk (add_zero ..)
  nsmul_zero a := by cases a; exact congrArg mk (zero_nsmul ..)
  nsmul_succ n a := by cases a; exact congrArg mk (succ_nsmul ..)
  zsmul_zero' a := by cases a; exact congrArg mk (zero_zsmul ..)
  zsmul_succ' n a := by cases a; exact congrArg mk (SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' n a := by cases a; exact congrArg mk (SubNegMonoid.zsmul_neg' ..)
  neg_add_cancel a := by cases a; exact congrArg mk (neg_add_cancel ..)
  add_comm a b := by cases a; cases b; exact congrArg mk (add_comm ..)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg mk (sub_eq_add_neg ..)

/-- Lift an additive homomorphism to `ScaledGroup`. -/
def mapAdd [AddCommGroup α] [AddCommGroup β] {r₁ r₂ : ℝ} (f : α →+ β) :
    ScaledGroup α r₁ →+ ScaledGroup β r₂ where
  toFun x := ⟨f x.val⟩
  map_zero' := congrArg mk f.map_zero
  map_add' x y := congrArg mk (f.map_add x.val y.val)

/-- Seminormed additive group structure with norm `‖x‖' = r * ‖x.val‖` when `0 ≤ r`. -/
@[implicit_reducible]
noncomputable def mkSeminormed [SeminormedAddCommGroup α] (hr : 0 ≤ r) :
    SeminormedAddCommGroup (ScaledGroup α r) :=
  { (inferInstance : AddCommGroup (ScaledGroup α r)) with
    norm := fun x => r * ‖x.val‖
    dist := fun x y => r * dist x.val y.val
    dist_self := fun x => by simp [dist_self]
    dist_comm := fun x y => by rw [dist_comm]
    dist_triangle := fun x y z => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle x.val y.val z.val) hr
    edist := fun x y => ENNReal.ofReal (r * dist x.val y.val)
    edist_dist := fun _ _ => rfl
    dist_eq := fun x y => by
      change r * dist x.val y.val = r * ‖-x.val + y.val‖
      rw [dist_eq_norm, show -x.val + y.val = y.val - x.val by abel, norm_sub_rev] }

end ScaledGroup

/-- Rescale the `J`-indexed norms of `X : Maps.{u} ι` by `(∏ i ∈ J, w i)⁻¹` (`0 < w i`). -/
noncomputable def scaleMaps {ι : Type} [DecidableEq ι]
    (X : Maps.{u} ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) : Maps.{u} ι where
  E s J := ScaledGroup (X.E s J) (∏ i ∈ J, w i)⁻¹
  V s J := ScaledGroup (X.V s J) (∏ i ∈ J, w i)⁻¹
  groupE _ _ := ScaledGroup.mkSeminormed (inv_nonneg.mpr (Finset.prod_nonneg fun i _ => (hw i).le))
  groupV _ _ := ScaledGroup.mkSeminormed (inv_nonneg.mpr (Finset.prod_nonneg fun i _ => (hw i).le))
  T s J := ScaledGroup.mapAdd (X.T s J)
  D s J := ScaledGroup.mapAdd (X.D s J)
  S s J := ScaledGroup.mapAdd (X.S s J)
  R s J := ScaledGroup.mapAdd (X.R s J)
  P s J G := ⟨X.P s J (fun K => (G K).val)⟩

/-- Norm rescaling by `(∏ i ∈ J, w i)⁻¹` preserves `Maps.Bounded` identically. -/
theorem scaleMaps_bounded {ι : Type} [DecidableEq ι]
    {X : Maps.{u} ι} {A : Schedule ι} {N : ℕ}
    (hX : X.Bounded A N) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (scaleMaps X w hw).Bounded A N := by
  let scale : Finset ι → ℝ := fun J => (∏ i ∈ J, w i)⁻¹
  have hscale_pos : ∀ J, 0 < scale J := fun J =>
    inv_pos.mpr (Finset.prod_pos fun i _ => hw i)
  have hscale_nn : ∀ J, 0 ≤ scale J := fun J => (hscale_pos J).le
  refine
    { read_lift := fun I hI s hr hs v =>
        congrArg ScaledGroup.mk (hX.read_lift I hI s hr hs v.val)
      step_lift := fun I hI s hr hs v =>
        congrArg ScaledGroup.mk (hX.step_lift I hI s hr hs v.val)
      lift_le := fun I hI s hr hs v => by
        change scale I * ‖X.D s I v.val‖ ≤ A.k s * (scale I * ‖v.val‖)
        calc
          scale I * ‖X.D s I v.val‖ ≤ scale I * (A.k s * ‖v.val‖) :=
            mul_le_mul_of_nonneg_left (hX.lift_le I hI s hr hs v.val) (hscale_nn I)
          _ = A.k s * (scale I * ‖v.val‖) := by ring
      read_le := fun I hI s hr hs G => by
        change scale I * ‖X.S s I G.val‖ ≤ A.k s * (scale I * ‖G.val‖)
        calc
          scale I * ‖X.S s I G.val‖ ≤ scale I * (A.k s * ‖G.val‖) :=
            mul_le_mul_of_nonneg_left (hX.read_le I hI s hr hs G.val) (hscale_nn I)
          _ = A.k s * (scale I * ‖G.val‖) := by ring
      kernel := fun I hI s hr hs G hS => by
        have hS0 : X.S (s + 1) I G.val = 0 := congrArg ScaledGroup.val hS
        change scale I * ‖X.T s I G.val‖ ≤ A.k s * A.L (s + 1) ^ (-1 - A.e I) * (scale I * ‖G.val‖)
        calc
          scale I * ‖X.T s I G.val‖ ≤ scale I * (A.k s * A.L (s + 1) ^ (-1 - A.e I) * ‖G.val‖) :=
            mul_le_mul_of_nonneg_left (hX.kernel I hI s hr hs G.val hS0) (hscale_nn I)
          _ = A.k s * A.L (s + 1) ^ (-1 - A.e I) * (scale I * ‖G.val‖) := by ring
      inverse_le := fun I hI s hr hs v => by
        change scale I * ‖X.R s I v.val‖ ≤ A.h s * A.L (s + 1) ^ A.e I * (scale I * ‖v.val‖)
        calc
          scale I * ‖X.R s I v.val‖ ≤ scale I * (A.h s * A.L (s + 1) ^ A.e I * ‖v.val‖) :=
            mul_le_mul_of_nonneg_left (hX.inverse_le I hI s hr hs v.val) (hscale_nn I)
          _ = A.h s * A.L (s + 1) ^ A.e I * (scale I * ‖v.val‖) := by ring
      general := fun I hI s hr hs G => by
        change scale I * ‖X.T s I G.val‖ ≤ A.K s * (scale I * ‖G.val‖)
        calc
          scale I * ‖X.T s I G.val‖ ≤ scale I * (A.K s * ‖G.val‖) :=
            mul_le_mul_of_nonneg_left (hX.general I hI s hr hs G.val) (hscale_nn I)
          _ = A.K s * (scale I * ‖G.val‖) := by ring
      product := fun I hI s hs G => by
        change scale I * ‖X.P s I (fun K => (G K).val)‖ ≤
          ∑ π : Finpartition I with 2 ≤ #π.parts,
            A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, (scale J * ‖(G J).val‖)
        calc
          scale I * ‖X.P s I (fun K => (G K).val)‖
              ≤ scale I * ∑ π : Finpartition I with 2 ≤ #π.parts,
                  A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, ‖(G J).val‖ :=
            mul_le_mul_of_nonneg_left (hX.product I hI s hs (fun K => (G K).val)) (hscale_nn I)
          _ = ∑ π : Finpartition I with 2 ≤ #π.parts,
                A.p s ^ (#π.parts - 1) * (scale I * ∏ J ∈ π.parts, ‖(G J).val‖) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun π _ => by ring
          _ = ∑ π : Finpartition I with 2 ≤ #π.parts,
                A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, (scale J * ‖(G J).val‖) := by
            refine Finset.sum_congr rfl fun π _ => ?_
            congr 1
            rw [Finset.prod_mul_distrib]
            congr 1
            change (∏ i ∈ I, w i)⁻¹ = ∏ J ∈ π.parts, (∏ i ∈ J, w i)⁻¹
            rw [← finpartition_prod_prod_eq π w, Finset.prod_inv_distrib] }

/-- Transport a recursion solution to the rescaled maps `scaleMaps`. -/
def scaleSolution {ι : Type} [DecidableEq ι]
    {X : Maps.{u} ι} {A : Schedule ι} {N : ℕ}
    {start : ∀ J : Finset ι, X.V (A.r J) J} (Y : X.Solution A N start)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (scaleMaps X w hw).Solution A N (fun J => ⟨start J⟩) where
  G s J := ⟨Y.G s J⟩
  Q s J := ⟨Y.Q s J⟩
  z s J := ⟨Y.z s J⟩
  v s J := ⟨Y.v s J⟩
  Q_top I hI := congrArg ScaledGroup.mk (Y.Q_top I hI)
  z_eq I hI s hr hs := congrArg ScaledGroup.mk (Y.z_eq I hI s hr hs)
  Q_eq I hI s hr hs := congrArg ScaledGroup.mk (Y.Q_eq I hI s hr hs)
  v_start I hI := congrArg ScaledGroup.mk (Y.v_start I hI)
  v_succ I hI s hr hs := congrArg ScaledGroup.mk (Y.v_succ I hI s hr hs)
  G_eq I hI s hr hs := congrArg ScaledGroup.mk (Y.G_eq I hI s hr hs)
  G_low I hI s hr hs := congrArg ScaledGroup.mk (Y.G_low I hI s hr hs)

/-- Weighted version of `sourceRecursion`: unnormalized starts `‖start J‖ ≤ A.c₀ * ∏ i ∈ J, w i`
(`0 < w i`) yield `‖Y.G s J‖ ≤ C * A.M s ^ (A.e J + ε) * ∏ i ∈ J, w i` with the exact same
schedule constant `C` independent of `N, X, w, start, Y`. -/
theorem sourceRecursion_weighted
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (w : ι → ℝ), (∀ i, 0 < w i) →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J),
        (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀ * ∏ i ∈ J, w i) →
      ∀ (Y : X.Solution A N start) (I : Finset ι), I.Nonempty → ∀ s, s ≤ N →
        ‖Y.G s I‖ ≤ C * A.M s ^ (A.e I + ε) * ∏ i ∈ I, w i := by
  obtain ⟨C₀, hC₀⟩ := sourceRecursion.{u} ι A hA ε hε0 hε1
  refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
  intro N X href hX w hw start hsmall Y I hI s hs
  have hsmall' : ∀ J : Finset ι, J.Nonempty →
      @Norm.norm ((scaleMaps X w hw).V (A.r J) J) ((scaleMaps X w hw).groupV (A.r J) J).toNorm
        ⟨start J⟩ ≤ A.c₀ := by
    intro J hJ
    have hpos : 0 < ∏ i ∈ J, w i := Finset.prod_pos fun i _ => hw i
    change (∏ i ∈ J, w i)⁻¹ * ‖start J‖ ≤ A.c₀
    calc
      (∏ i ∈ J, w i)⁻¹ * ‖start J‖ ≤ (∏ i ∈ J, w i)⁻¹ * (A.c₀ * ∏ i ∈ J, w i) :=
        mul_le_mul_of_nonneg_left (hsmall J hJ) (inv_nonneg.mpr hpos.le)
      _ = A.c₀ := by field_simp [hpos.ne']
  have hb := (hC₀ N (scaleMaps X w hw) href (scaleMaps_bounded hX w hw)
    (fun J => ⟨start J⟩) hsmall' (scaleSolution Y w hw) I hI s hs).1
  have hposI : 0 < ∏ i ∈ I, w i := Finset.prod_pos fun i _ => hw i
  change (∏ i ∈ I, w i)⁻¹ * ‖Y.G s I‖ ≤ C₀ * A.M s ^ (A.e I + ε) at hb
  have hb' : (∏ i ∈ I, w i)⁻¹ * ‖Y.G s I‖ ≤ max C₀ 0 * A.M s ^ (A.e I + ε) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_pos_of_pos (schedule_pos_M A hA s) _).le)
  calc
    ‖Y.G s I‖ = ((∏ i ∈ I, w i)⁻¹ * ‖Y.G s I‖) * ∏ i ∈ I, w i := by
      field_simp [hposI.ne']
    _ ≤ max C₀ 0 * A.M s ^ (A.e I + ε) * ∏ i ∈ I, w i :=
      mul_le_mul_of_nonneg_right hb' hposI.le

/-- Weighted full-moment bound from `sourceRecursion`: unnormalized starts
`‖start J‖ ≤ A.c₀ * ∏ i ∈ J, w i` (`0 < w i`) give
`normFullMoment (Y.G s) I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) * ∏ i ∈ I, w i`,
with `C ≥ 0` independent of `N, X, w, start, Y, I, s`. -/
theorem fullMoment_bound_sourceRecursion_weighted
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (w : ι → ℝ), (∀ i, 0 < w i) →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J),
        (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀ * ∏ i ∈ J, w i) →
      ∀ (Y : X.Solution A N start) (I : Finset ι) (s : ℕ), s ≤ N →
        normFullMoment (Y.G s) I ≤
          (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) * ∏ i ∈ I, w i := by
  obtain ⟨C, hC, hb⟩ := fullMoment_bound_sourceRecursion.{u} ι A hA ε hε0 hε1
  refine ⟨C, hC, ?_⟩
  intro N X href hX w hw start hsmall Y I s hs
  have hsmall' : ∀ J : Finset ι, J.Nonempty →
      @Norm.norm ((scaleMaps X w hw).V (A.r J) J) ((scaleMaps X w hw).groupV (A.r J) J).toNorm
        ⟨start J⟩ ≤ A.c₀ := by
    intro J hJ
    have hpos : 0 < ∏ i ∈ J, w i := Finset.prod_pos fun i _ => hw i
    change (∏ i ∈ J, w i)⁻¹ * ‖start J‖ ≤ A.c₀
    calc
      (∏ i ∈ J, w i)⁻¹ * ‖start J‖ ≤ (∏ i ∈ J, w i)⁻¹ * (A.c₀ * ∏ i ∈ J, w i) :=
        mul_le_mul_of_nonneg_left (hsmall J hJ) (inv_nonneg.mpr hpos.le)
      _ = A.c₀ := by field_simp [hpos.ne']
  have hmom := hb N (scaleMaps X w hw) href (scaleMaps_bounded hX w hw)
    (fun J => ⟨start J⟩) hsmall' (scaleSolution Y w hw) I s hs
  have hposI : 0 < ∏ i ∈ I, w i := Finset.prod_pos fun i _ => hw i
  have heq : normFullMoment ((scaleSolution Y w hw).G s) I =
      (∏ i ∈ I, w i)⁻¹ * normFullMoment (Y.G s) I := by
    unfold normFullMoment fullMoment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    change ∏ J ∈ π.parts, ((∏ i ∈ J, w i)⁻¹ * ‖Y.G s J‖) =
      (∏ i ∈ I, w i)⁻¹ * ∏ J ∈ π.parts, ‖Y.G s J‖
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← finpartition_prod_prod_eq π w, Finset.prod_inv_distrib]
  rw [heq] at hmom
  calc
    normFullMoment (Y.G s) I = ((∏ i ∈ I, w i)⁻¹ * normFullMoment (Y.G s) I) * ∏ i ∈ I, w i := by
      field_simp [hposI.ne']
    _ ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) * ∏ i ∈ I, w i :=
      mul_le_mul_of_nonneg_right hmom hposI.le

/-- `s = 0` specialization of `fullMoment_bound_sourceRecursion_weighted`. -/
theorem fullMoment_bound_sourceRecursion_weighted_at_zero
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Schedule ι) (hA : A.Admissible)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (X : Maps.{u} ι), (∀ J : Finset ι, J.Nonempty → A.r J ≤ N) → X.Bounded A N →
      ∀ (w : ι → ℝ), (∀ i, 0 < w i) →
      ∀ (start : ∀ J : Finset ι, X.V (A.r J) J),
        (∀ J : Finset ι, J.Nonempty → ‖start J‖ ≤ A.c₀ * ∏ i ∈ J, w i) →
      ∀ (Y : X.Solution A N start) (I : Finset ι),
        normFullMoment (Y.G 0) I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * ∏ i ∈ I, w i := by
  obtain ⟨C, hC, hb⟩ := fullMoment_bound_sourceRecursion_weighted.{u} ι A hA ε hε0 hε1
  refine ⟨C, hC, fun N X href hX w hw start hsmall Y I => ?_⟩
  have h := hb N X href hX w hw start hsmall Y I 0 (Nat.zero_le N)
  rw [schedule_M_zero, Real.one_rpow, mul_one] at h
  exact h

end TargetSourceMoments
