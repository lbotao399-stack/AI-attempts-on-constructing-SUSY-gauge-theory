import StripMassRecovery

/-! # The signed residual after reflection of either half

The comparison uses the positive-mass diagonal ratios pointwise.
The error is charged once against the original massive vacuum.
-/
namespace Paper.Reflection
open MeasureTheory
open scoped ComplexOrder
noncomputable section

private theorem strip_project_le {x y : ℂ} (hy : 0 ≤ y) :
    ‖(max x.re 0 : ℝ) - x‖ ≤ ‖y-x‖ := by
  have h := Complex.le_def.mp hy
  simp only [Complex.zero_re,Complex.zero_im] at h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,← h.2]
  apply add_le_add_left
  rcases le_total 0 x.re with hp|hp
  · rw [max_eq_left hp,sub_self,zero_mul]
    exact mul_self_nonneg _
  · rw [max_eq_right hp]
    exact mul_self_le_mul_self (sub_nonneg.mpr hp) (sub_le_sub_right h.1 _)

theorem strip_ratio_bound {K v : ℝ} {x : ℂ} (hK : 0 ≤ K) (hv : 0 ≤ v)
    (hx : ‖x‖ ≤ K * v) : ‖x/(v:ℂ)‖ ≤ K := by
  rcases hv.eq_or_lt with h|h
  · simp [← h,hK]
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.le]
  exact (div_le_iff₀ h).mpr hx

theorem strip_half_sum {a b : ℂ} {K : ℝ} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) :
    ‖(a+b)/2‖ ≤ K := by
  rw [norm_div]
  norm_num
  linarith only [ha,hb,norm_add_le a b]

theorem strip_half_sign {a b : ℂ} {ε : ℝ}
    (ha : ∃ x : ℂ, 0 ≤ x ∧ ‖x-a‖ ≤ ε)
    (hb : ∃ y : ℂ, 0 ≤ y ∧ ‖y-b‖ ≤ ε) :
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - (a+b)/2‖ ≤ ε := by
  obtain ⟨x,hx,hxa⟩ := ha
  obtain ⟨y,hy,hyb⟩ := hb
  refine ⟨(x+y)/2,div_nonneg (add_nonneg hx hy) (by norm_num),?_⟩
  rw [← sub_div,show x + y - (a+b) = (x-a)+(y-b) by abel]
  exact strip_half_sum hxa hyb

theorem strip_fold_estimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → ℝ} {A M : Ω → ℂ} {K ε c : ℝ}
    (hc : 0 < c) (hp : ∀ u, 0 ≤ P u) (hi : Integrable P μ)
    (hm : Integrable M μ) (ha : Measurable A) (hb : ∀ u, ‖A u‖ ≤ K)
    (hd : ∀ u, ∃ y : ℂ, 0 ≤ y ∧ ‖y-A u‖ ≤ ε) {s : ℂ} (hs : 0 ≤ s) :
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - (∫ u, M u ∂μ)/(c:ℂ)‖ ≤
      (ε * (∫ u, P u ∂μ) + ‖(∫ u, (P u:ℂ)*A u - M u ∂μ) + s‖) / c := by
  let Y := fun u => ((max (A u).re 0 : ℝ) : ℂ)
  have hY (u) : 0 ≤ Y u := Complex.zero_le_real.mpr (le_max_right _ _)
  have hY' : Measurable Y :=
    Complex.continuous_ofReal.measurable.comp
      ((Complex.continuous_re.measurable.comp ha).max measurable_const)
  have hE (u) : ‖Y u - A u‖ ≤ ε := by
    obtain ⟨y,hy,he⟩ := hd u
    exact (strip_project_le hy).trans he
  have hP := Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hA : Integrable (fun u => (P u:ℂ) * A u) μ := by
    apply (hi.mul_const K).mono' (hP.mul ha.aestronglyMeasurable)
    refine ae_of_all _ fun u => ?_
    rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp u)]
    exact mul_le_mul_of_nonneg_left (hb u) (hp u)
  have he : ∀ᵐ u ∂μ, ‖(P u:ℂ)*Y u - (P u:ℂ)*A u‖ ≤ ε * P u := by
    refine ae_of_all _ fun u => ?_
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp u),mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hE u) (hp u)
  have hI : Integrable (fun u => (P u:ℂ)*Y u - (P u:ℂ)*A u) μ :=
    (hi.const_mul ε).mono' ((hP.mul hY'.aestronglyMeasurable).sub hA.aestronglyMeasurable) he
  have hy : Integrable (fun u => (P u:ℂ)*Y u) μ := by
    refine (hI.add hA).congr (ae_of_all _ fun u => ?_)
    exact sub_add_cancel _ _
  have hz : 0 ≤ ∫ u, (P u:ℂ)*Y u ∂μ :=
    integral_nonneg fun u => mul_nonneg (Complex.zero_le_real.mpr (hp u)) (hY u)
  refine ⟨_,div_nonneg (add_nonneg hz hs) (Complex.zero_le_real.mpr hc.le),?_⟩
  rw [← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hc.le]
  apply div_le_div_of_nonneg_right _ hc.le
  rw [show (∫ u, (P u:ℂ)*Y u ∂μ) + s - (∫ u, M u ∂μ) =
    ((∫ u, (P u:ℂ)*Y u ∂μ) - ∫ u, (P u:ℂ)*A u ∂μ) +
      ((∫ u, (P u:ℂ)*A u ∂μ) - (∫ u, M u ∂μ) + s) by abel,
    integral_sub hA hm]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [← integral_sub hy hA,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hI.norm (hi.const_mul ε) he)

end
end Paper.Reflection
