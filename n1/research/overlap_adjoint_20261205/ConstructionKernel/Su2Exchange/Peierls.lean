import Su2Exchange.Rooted

/-! Rooted large-field regions enumerated by exposing one active site at a time. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {A : I → Finset I} {K U C : Finset I} {i : I} {q : ℝ}

/-- Every nonempty part either meets a prescribed site or has an incoming
edge from another site of the animal. Directed edges suffice. -/
def Anchored (A : I → Finset I) (K C : Finset I) : Prop :=
  ∀ T ⊆ C, T.Nonempty → (∃ j ∈ T, j ∈ K) ∨ ∃ l ∈ C, l ∉ T ∧ ∃ j ∈ T, j ∈ A l

noncomputable def animals (A : I → Finset I) (K U : Finset I) : Finset (Finset I) := by
  classical
  exact U.powerset.filter (Anchored A K)

omit [Fintype I] [DecidableEq I] in
theorem in_animals : C ∈ animals A K U ↔ C ⊆ U ∧ Anchored A K C := by
  classical
  simp [animals]

omit [Fintype I] in
theorem skip_site (h : C ∈ animals A K U) (hi : i ∉ C) :
    C ∈ animals A (K.erase i) (U.erase i) := by
  obtain ⟨hs,hc⟩ := in_animals.mp h
  apply in_animals.mpr
  refine ⟨fun j hj => mem_erase.mpr ⟨fun e => hi (e ▸ hj),hs hj⟩,?_⟩
  intro T hT ht
  rcases hc T hT ht with ⟨j,hj,hj'⟩|h'
  · exact Or.inl ⟨j,hj,mem_erase.mpr ⟨fun e => hi (e ▸ hT hj),hj'⟩⟩
  exact Or.inr h'

omit [Fintype I] in
theorem take_site (h : C ∈ animals A K U) (i : I) :
    C.erase i ∈ animals A (K.erase i ∪ A i) (U.erase i) := by
  obtain ⟨hs,hc⟩ := in_animals.mp h
  apply in_animals.mpr
  refine ⟨erase_subset_erase i hs,?_⟩
  intro T hT ht
  rcases hc T (hT.trans (erase_subset _ _)) ht with ⟨j,hj,hj'⟩|⟨l,hl,hl',j,hj,hj'⟩
  · exact Or.inl ⟨j,hj,mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp (hT hj)).1,hj'⟩)⟩
  by_cases he : l = i
  · subst l
    exact Or.inl ⟨j,hj,mem_union_right _ hj'⟩
  exact Or.inr ⟨l,mem_erase.mpr ⟨he,hl⟩,hl',j,hj,hj'⟩

end XuGap.Su2Construction.Exchange
end

/-! Sum simultaneous disjoint components using one deletion and one inclusion at each exposed site. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {A : I → Finset I} {K U C : Finset I} {i : I} {q : ℝ}

omit [Fintype I] in
theorem expose (hq : 0 ≤ q) (A : I → Finset I) (K U : Finset I) (i : I) :
    (∑ C ∈ animals A K U, q^C.card) ≤
      q * (∑ C ∈ animals A (K.erase i ∪ A i) (U.erase i), q^C.card) +
      ∑ C ∈ animals A (K.erase i) (U.erase i), q^C.card := by
  rw [← sum_filter_add_sum_filter_not _ (fun C => i ∈ C)]
  apply add_le_add
  · let R := (animals A K U).filter (fun C => i ∈ C)
    let f := fun C : Finset I => C.erase i
    have hi : ∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y := by
      intro x hx y hy he
      have h := congrArg (insert i) he
      unfold f at h
      rwa [insert_erase (mem_filter.mp hx).2,insert_erase (mem_filter.mp hy).2] at h
    have hsub : R.image f ⊆ animals A (K.erase i ∪ A i) (U.erase i) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact take_site (mem_filter.mp hy).1 _
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hq)
    rw [sum_image hi,mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun C hC => ?_
    rw [mul_comm,← pow_succ,card_erase_add_one (mem_filter.mp hC).2]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  exact fun _ hx => skip_site (mem_filter.mp hx).1 (mem_filter.mp hx).2

omit [Fintype I] in
theorem weighted_animals (hq : 0 ≤ q) (hsmall : ∀ j, q * 2^(A j).card ≤ 1)
    (K U : Finset I) : (∑ C ∈ animals A K U, q^C.card) ≤ 2^K.card := by
  induction U using Finset.strongInductionOn generalizing K with
  | _ U ih =>
    by_cases h : (K ∩ U).Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨hK,hU⟩ := mem_inter.mp hj
      have h₁ := ih (U.erase j) (erase_ssubset hU) (K.erase j ∪ A j)
      have h₂ := ih (U.erase j) (erase_ssubset hU) (K.erase j)
      apply (expose hq A K U j).trans
      apply (add_le_add (mul_le_mul_of_nonneg_left h₁ hq) h₂).trans
      have hc := pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) (card_union_le (K.erase j) (A j))
      apply (add_le_add (mul_le_mul_of_nonneg_left hc hq) le_rfl).trans
      rw [pow_add,← card_erase_add_one hK,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right (hsmall j) (show (0:ℝ) ≤ 2^(K.erase j).card by positivity)]
    have hsub : animals A K U ⊆ {∅} := by
      intro C hC
      obtain ⟨hs,hC⟩ := in_animals.mp hC
      rw [mem_singleton,← not_nonempty_iff_eq_empty]
      intro hn
      rcases hC C Subset.rfl hn with ⟨j,hj,hj'⟩|⟨j,hj,hj',_⟩
      · exact h ⟨j,mem_inter.mpr ⟨hj',hs hj⟩⟩
      exact hj' hj
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    simp only [sum_singleton,card_empty,pow_zero]
    exact one_le_pow₀ (by norm_num)

end XuGap.Su2Construction.Exchange
end

/-! The least closed family of bad sites covering the prescribed sites pays for the full marked energy. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {A : I → Finset I} {K U C : Finset I} {i : I} {q : ℝ}

/-- The surgery may touch exactly these bad coordinates. No bad
out-neighbor of the region is left on the exterior. -/
def ClosedRegion (A : I → Finset I) (U C : Finset I) : Prop :=
  C ⊆ U ∧ ∀ i ∈ C, ∀ j ∈ A i, j ∈ U → j ∈ C

omit [Fintype I] in
theorem isolate (A : I → Finset I) (K U : Finset I) :
    ∃ C ∈ animals A K U, ClosedRegion A U C ∧ K ∩ U ⊆ C := by
  classical
  let S := U.powerset.filter (fun C => ClosedRegion A U C ∧ K ∩ U ⊆ C)
  have hu : U ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    ⟨Subset.rfl,fun _ _ _ _ h => h⟩,inter_subset_right⟩
  obtain ⟨C,hC,hmin⟩ := exists_min_image S Finset.card ⟨_,hu⟩
  obtain ⟨hsub,hcl,hh⟩ := mem_filter.mp hC
  refine ⟨C,in_animals.mpr ⟨hcl.1,?_⟩,hcl,hh⟩
  intro T hT ht
  by_contra bad
  have hm : C \ T ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hcl.1),
      ⟨sdiff_subset.trans hcl.1,?_⟩,?_⟩
    · intro l hl j hj hu'
      obtain ⟨hl,hl'⟩ := mem_sdiff.mp hl
      exact mem_sdiff.mpr ⟨hcl.2 l hl j hj hu',fun he =>
        bad (Or.inr ⟨l,hl,hl',j,he,hj⟩)⟩
    exact fun j hj => mem_sdiff.mpr ⟨hh hj,fun h =>
      bad (Or.inl ⟨j,h,(mem_inter.mp hj).1⟩)⟩
  exact (not_lt.mpr (hmin _ hm)) (card_lt_card (sdiff_ssubset hT ht))

variable {Y : Type}

def hot (u : Y → ℝ) (a : ℝ) (w : I → Y) :=
  univ.filter fun i => a < (u (w i))^2

omit [DecidableEq I] in
theorem hot_energy {u : Y → ℝ} {a : ℝ} {w : I → Y}
    (h : C ⊆ hot u a w) : (C.card : ℝ) * a ≤ energy u C w := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (mem_filter.mp (h hi)).2.le

theorem cover_energy {u : Y → ℝ} {a : ℝ} {w : I → Y} (ha : 0 ≤ a)
    (h : K ∩ hot u a w ⊆ C) :
    energy u K w ≤ (K.card : ℝ) * a + energy u C w := by
  have h₁ : (∑ i ∈ K \ hot u a w, (u (w i))^2) ≤ (K.card : ℝ) * a := by
    apply (sum_le_card_nsmul _ _ a ?_).trans
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) ha
    intro i hi
    exact le_of_not_gt fun hx => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=fun i => (u (w i))^2) h
    (fun _ _ _ => sq_nonneg _)
  unfold energy
  rw [← sum_inter_add_sum_diff K (hot u a w),add_comm]
  exact add_le_add h₁ h₂

end XuGap.Su2Construction.Exchange
end

/-! An integrated local moment can be obtained directly, avoiding a separate layer cake over the energy. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} {u : Y → ℝ} {A : I → Finset I}
    {a t r c : ℝ} {W : (I → Y) → ℝ} {J : Finset I → (I → Y) → ℝ}

/-- A simultaneous change of variables. J is the density at the image
times its Jacobian. The bound is needed only when the region consists
of complete bad components and the original density is positive. -/
def Compress (A : I → Finset I) (u : Y → ℝ) (a r c : ℝ) (W : (I → Y) → ℝ)
    (J : Finset I → (I → Y) → ℝ) : Prop :=
  ∀ C w, 0 < W w → ClosedRegion A (hot u a w) C →
    W w ≤ Real.exp (C.card * c - r * energy u C w) * J C w

def penalty (a t r c : ℝ) := Real.exp (c - (r-t)*a)

theorem reduced_cost (ht : 0 ≤ t) (hr : t ≤ r) (ha : 0 ≤ a)
    {K C : Finset I} {w : I → Y} (hC : C ⊆ hot u a w) (hK : K ∩ hot u a w ⊆ C) :
    Real.exp (t * energy u K w) * Real.exp (C.card * c - r * energy u C w) ≤
      Real.exp (t*a)^K.card * penalty a t r c ^ C.card := by
  rw [penalty,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (cover_energy ha hK) ht,
    mul_le_mul_of_nonneg_left (hot_energy hC) (sub_nonneg.mpr hr)]

theorem compress_bound (ht : 0 ≤ t) (hr : t ≤ r) (ha : 0 ≤ a)
    (hc : Compress A u a r c W J) (hj : ∀ C w, 0 ≤ J C w)
    (K : Finset I) (w : I → Y) :
    Real.exp (t * energy u K w) * W w ≤ Real.exp (t*a)^K.card *
      ∑ C ∈ animals A K univ, penalty a t r c ^ C.card * J C w := by
  have hq : 0 ≤ penalty a t r c := (Real.exp_pos _).le
  have hx (C : Finset I) (_ : C ∈ animals A K univ) :
      0 ≤ penalty a t r c ^ C.card * J C w := mul_nonneg (by positivity) (hj _ _)
  by_cases hp : 0 < W w
  · obtain ⟨C,hC,hcl,hK⟩ := isolate A K (hot u a w)
    have hm : C ∈ animals A K univ := in_animals.mpr ⟨subset_univ _,(in_animals.mp hC).2⟩
    apply (mul_le_mul_of_nonneg_left (hc C w hp hcl) (Real.exp_pos _).le).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (reduced_cost ht hr ha hcl.1 hK) (hj C w)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_le_sum hx hm) (by positivity)
  exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_of_not_gt hp)).trans
    (mul_nonneg (by positivity) (sum_nonneg hx))

end XuGap.Su2Construction.Exchange
end

/-! Exponential moments for all prescribed sets from one simultaneous surgery per closed bad region. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} {u : Y → ℝ} {A : I → Finset I}
    {a t r c : ℝ} {W : (I → Y) → ℝ} {J : Finset I → (I → Y) → ℝ}

variable [MeasurableSpace Y] {μ : Measure (I → Y)}


theorem peierls (ht : 0 ≤ t) (hr : t ≤ r) (ha : 0 ≤ a) (hu : Measurable u)
    (hW : Measurable W) (hw : ∀ w, 0 ≤ W w)
    (hc : Compress A u a r c W J) (hj : ∀ C w, 0 ≤ J C w)
    (hi : ∀ C, Integrable (J C) μ)
    (hjac : ∀ C, (∫ w, J C w ∂μ) ≤ ∫ w, W w ∂μ)
    (hsmall : ∀ j, penalty a t r c * 2^(A j).card ≤ 1)
    (K : Finset I) :
    Integrable (fun w => Real.exp (t * energy u K w) * W w) μ ∧
    (∫ w, Real.exp (t * energy u K w) * W w ∂μ) ≤
      (Real.exp (t*a)*2)^K.card * ∫ w, W w ∂μ := by
  let q := penalty a t r c
  have hq : 0 ≤ q := (Real.exp_pos _).le
  let S := animals A K univ
  let f := fun C : Finset I => fun w => q^C.card * J C w
  have hint (C : Finset I) (_ : C ∈ S) : Integrable (f C) μ := (hi C).const_mul _
  have hb := (integrable_finset_sum S hint).const_mul (Real.exp (t*a)^K.card)
  have he : Measurable (energy u K) :=
    K.measurable_sum fun i _ => (hu.comp (measurable_pi_apply i)).pow_const 2
  have hbound := compress_bound ht hr ha hc hj K
  have hmain : Integrable (fun w => Real.exp (t * energy u K w) * W w) μ := by
    apply hb.mono' (((measurable_const.mul he).exp).mul hW).aestronglyMeasurable
    apply Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hw w))]
    exact hbound w
  refine ⟨hmain,(integral_mono hmain hb hbound).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ hint,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (weighted_animals hq hsmall K univ)
    (integral_nonneg hw))
  rw [sum_mul]
  refine sum_le_sum fun C _ => ?_
  rw [show f C = fun w => q^C.card * J C w from rfl,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hjac C) (by positivity)

end XuGap.Su2Construction.Exchange
end
