import XuGap.ShellDerivative
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
theorem actualPositiveShellTail (A : Momentum → H →L[ℂ] H)
    (a : RegularBand A) (ha : ∀ x, ‖A x‖ ≤ 1) (g : 𝓢(Momentum,ℂ)) (τ : ℕ → ℝ)
    (hWeight : ∀ ε : ℝ, 0 < ε →
      ∃ h : Momentum → ℝ, Integrable h ∧ (∀ x, 0 ≤ h x) ∧
      (∫ x, max 0 (‖inverseKernel g x‖-h x)) ≤ ε ∧
      ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ (∀ j, 0 ≤ b j) ∧
        (∀ j v, (∫ x,h x*‖A (shellShift (τ j) x) v‖^2) ≤ b j*‖v‖^2)) :
    Tendsto (fun j => shellRead g (τ j) A) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨h,hi,hpos,hsmall,b,hb,hb0,hSquare⟩ := hWeight (ε/4) (by positivity)
  let k : Momentum → ℝ := fun x => max 0 (‖inverseKernel g x‖-h x)
  have hk : Integrable k := by
    simpa only [k,max_comm] using ((inverseKernel g).integrable.norm.sub hi).pos_part
  have hmass : 0 ≤ ∫ x,h x := integral_nonneg hpos
  let δ := ε/(4*(1+∫ x,h x))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hdM : δ*(∫ x,h x) ≤ ε/4 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 4*(1+∫ x,h x))).2
    nlinarith
  have hb' : Tendsto (fun j => δ⁻¹*b j) atTop (𝓝 0) := by
    simpa using hb.const_mul δ⁻¹
  filter_upwards [hb'.eventually (gt_mem_nhds (show (0:ℝ)<ε/4 by positivity))] with j hj
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  have hunit (v : H) (hv : ‖v‖=1) : ‖shellRead g (τ j) A v‖ ≤ ε/2+δ⁻¹*b j := by
    have hnorm (x : Momentum) : ‖A (shellShift (τ j) x) v‖ ≤ 1 := by
      exact ((A _).le_of_opNorm_le (ha _) v).trans_eq (by rw [hv,one_mul])
    have hiA : Integrable (fun x => h x*‖A (shellShift (τ j) x) v‖^2) := by
      have hc : AEStronglyMeasurable (fun x => h x*‖A (shellShift (τ j) x) v‖^2) := by
        exact hi.aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℂ H v).continuous.comp (a.cont.comp (shellShift_cont _))).norm.pow 2).aestronglyMeasurable
      refine hi.mono' hc (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hpos x) (sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2) (hpos x)).trans_eq (by ring)
    have hI : Integrable (fun x => δ*h x+δ⁻¹*(h x*‖A (shellShift (τ j) x) v‖^2)+k x) :=
      ((hi.const_mul δ).add (hiA.const_mul δ⁻¹)).add hk
    have hread : shellRead g (τ j) A v =
        ∫ x, inverseKernel g x • A (shellShift (τ j) x) v := by
      unfold shellRead
      exact ContinuousLinearMap.integral_apply (a.integrable (inverseKernel g) _) v
    rw [hread]
    refine (norm_integral_le_of_norm_le hI ?_).trans ?_
    · filter_upwards with x
      rw [norm_smul]
      let d := ‖A (shellShift (τ j) x) v‖
      have hd0 : 0 ≤ d := norm_nonneg _
      have hd1 : d ≤ 1 := hnorm x
      have hle : d ≤ δ+δ⁻¹*d^2 := by
        have heq : δ+δ⁻¹*d^2=(δ^2+d^2)/δ := by field_simp; ring
        rw [heq]
        exact (le_div_iff₀ hd).2 (by nlinarith [sq_nonneg (d-δ)])
      have hw : ‖inverseKernel g x‖ ≤ h x+k x := by
        dsimp [k]; linarith [le_max_right 0 (‖inverseKernel g x‖-h x)]
      have hk0 : 0 ≤ k x := le_max_left _ _
      calc
        ‖inverseKernel g x‖*d ≤ (h x+k x)*d := mul_le_mul_of_nonneg_right hw hd0
        _ = h x*d+k x*d := add_mul _ _ _
        _ ≤ h x*(δ+δ⁻¹*d^2)+k x := add_le_add
          (mul_le_mul_of_nonneg_left hle (hpos x)) (mul_le_of_le_one_right hk0 hd1)
        _ = _ := by dsimp [d]; ring
    · change (∫ x, ((fun x => δ*h x)+(fun x => δ⁻¹*(h x*‖A (shellShift (τ j) x) v‖^2))) x+k x) ≤ _
      rw [integral_add ((hi.const_mul δ).add (hiA.const_mul δ⁻¹)) hk]
      change (∫ x, δ*h x+δ⁻¹*(h x*‖A (shellShift (τ j) x) v‖^2))+(∫x,k x) ≤ _
      rw [integral_add (hi.const_mul δ) (hiA.const_mul δ⁻¹),integral_const_mul,integral_const_mul]
      have hs := hSquare j v
      rw [hv,one_pow,mul_one] at hs
      have hh := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hd.le)
      linarith
  have hbound : ‖shellRead g (τ j) A‖ ≤ ε/2+δ⁻¹*b j := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by have := hb0 j; positivity)
    intro v
    by_cases hv : v=0
    · simp [hv]
    · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w := ((‖v‖⁻¹:ℝ):ℂ) • v
      have hw : ‖w‖=1 := by
        dsimp [w]
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv0.le),
          inv_mul_cancel₀ hv0.ne']
      have heq : v=(‖v‖:ℂ) • w := by
        dsimp [w]
        rw [smul_smul,mul_inv_cancel₀ hv0.ne',one_smul]
      calc
        ‖shellRead g (τ j) A v‖ = ‖shellRead g (τ j) A ((‖v‖:ℂ) • w)‖ := by rw [← heq]
        _ = ‖v‖ * ‖shellRead g (τ j) A w‖ := by
          rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hv0.le]
        _ ≤ ‖v‖*(ε/2+δ⁻¹*b j) := mul_le_mul_of_nonneg_left (hunit w hw) hv0.le
        _ = _ := mul_comm _ _
  exact hbound.trans_lt (by linarith)

#print axioms XuGap.actualPositiveShellTail
end XuGap
