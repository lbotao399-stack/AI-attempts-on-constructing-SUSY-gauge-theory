import XuGap.AverageOperator
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (r : ℝ) (A : H →L[ℂ] H) (f : TimeTest)
theorem actualAverage_positive (hA : ∀ x : H, 0 ≤ (⟪x,A x⟫_ℂ).re)
    (hf : ∀ t, 0 ≤ (f t).re ∧ (f t).im=0) (x : H) :
    0 ≤ (⟪x,S.average r A f x⟫_ℂ).re := by
  rw [S.average_inner]
  have he := Complex.reCLM.integral_comp_comm (S.weak_int r A f x x)
  change (∫ t, (f t * ⟪x,S.timeOrbit r A t x⟫_ℂ).re) =
    (∫ t, f t * ⟪x,S.timeOrbit r A t x⟫_ℂ).re at he
  rw [← he]
  apply integral_nonneg
  intro t
  change 0 ≤ (f t * ⟪x,S.timeOrbit r A t x⟫_ℂ).re
  rw [Complex.mul_re,(hf t).2,zero_mul,sub_zero,JointSpectrum.timeOrbit,S.transport_inner]
  exact mul_nonneg (hf t).1 (hA _)

theorem actualAverage_close (hm : (∫ t, f t)=1)
    (C : ℝ) (_hC : 0 ≤ C) (x : H)
    (hn : (∫ t, ‖f t‖)=1)
    (hclose : ∀ t, f t ≠ 0 → ‖S.timeOrbit r A t x-A x‖ ≤ C) :
    ‖S.average r A f x-A x‖ ≤ C := by
  rw [S.average_apply]
  have he : (∫ t, f t • S.timeOrbit r A t x)-A x =
      ∫ t, f t • (S.timeOrbit r A t x-A x) := by
    simp_rw [smul_sub]
    rw [integral_sub (S.average_int r A f x) (f.integrable.smul_const (A x)),
      integral_smul_const,hm,one_smul]
  rw [he]
  refine (norm_integral_le_of_norm_le (f.integrable.norm.mul_const C) ?_).trans_eq ?_
  · filter_upwards with t
    by_cases ht : f t = 0
    · simp [ht]
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hclose t ht) (norm_nonneg _)
  · rw [integral_mul_const,hn,one_mul]

theorem actualAverage_bump_approx (δ R : ℝ) (hd : 0 < δ) (hR : 0 < R) (x : H) :
    ∃ b : ContDiffBump (0:ℝ), b.rOut ≤ R ∧
      ‖S.average r A (timeBump b) x-A x‖ ≤ δ := by
  have hc := (S.timeOrbit_cont r A x).continuousAt (x:=(0:ℝ))
  have h0 : S.timeOrbit r A 0 x = A x := by
    simp [JointSpectrum.timeOrbit,S.transport_zero]
  obtain ⟨ε,hε,h⟩ := Metric.continuousAt_iff.mp hc δ hd
  let a := min R (ε/2)
  have ha : 0 < a := lt_min hR (by positivity)
  let b : ContDiffBump (0:ℝ) := ⟨a/2,a,by positivity,by linarith⟩
  have hb : b.rOut ≤ R := min_le_left _ _
  refine ⟨b,hb,actualAverage_close S r A (timeBump b) (bumpSeed b hb).mass δ hd.le x
    (bumpSeed b hb).norm fun t ht => ?_⟩
  have hs := (bumpSeed b hb).support (show t ∈ Function.support ⇑(bumpSeed b hb).f from ht)
  have he : ‖t‖ < ε := by
    rw [Metric.mem_closedBall,dist_zero_right] at hs
    -- use narrower actual bump radius a, not merely R
    have hs' := (bumpSeed b (le_refl b.rOut)).support
      (show t ∈ Function.support ⇑(bumpSeed b (le_refl b.rOut)).f from ht)
    rw [Metric.mem_closedBall,dist_zero_right] at hs'
    change ‖t‖ ≤ a at hs'
    exact hs'.trans_lt ((min_le_right R (ε/2)).trans_lt (by linarith))
  have h1 := h (show dist t 0 < ε by simpa [dist_zero_right] using he)
  rw [dist_eq_norm,h0] at h1
  exact h1.le

#print axioms XuGap.actualAverage_positive
#print axioms XuGap.actualAverage_close
#print axioms XuGap.actualAverage_bump_approx
end XuGap
