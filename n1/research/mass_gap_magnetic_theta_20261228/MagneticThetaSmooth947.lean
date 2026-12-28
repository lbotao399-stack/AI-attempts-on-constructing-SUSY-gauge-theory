import XuGap.MagneticTheta947

namespace XuGap.MagneticThetaSmooth947
open XuGap.MagneticLandauFourierSynthesis947 XuGap.MagneticTheta947
noncomputable section

/-- Normal convergence of every weighted theta series locally in both
real variables. -/
theorem theta_weighted_continuous (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k, ‖A k‖ ≤ C) (p:ℕ) :
    Continuous (fun z : ℝ×ℝ => ∑' k:ℤ, (k:ℂ)^p *
      (gaussianCoeff m A k z.1 * fourier k (z.2:UnitAddCircle))) := by
  rw [continuous_iff_continuousAt]
  intro z
  let R := |z.1|+1
  let d := Real.pi/(2*(m:ℝ))
  let B := Real.exp (Real.pi*(m:ℝ)*R^2)*C
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : 0 < d := by dsimp [d]; positivity
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hA 0)
  have hsum := (int_poly_exp_summable p d hd).mul_left B
  let U : Set (ℝ×ℝ) := {v | |v.1| < R}
  have hU : IsOpen U := isOpen_lt continuous_fst.abs continuous_const
  have hz : z∈U := by change |z.1| < |z.1|+1; linarith
  apply ContinuousOn.continuousAt _ (hU.mem_nhds hz)
  refine continuousOn_tsum (f:=fun (k:ℤ) (v:ℝ×ℝ) => (k:ℂ)^p*
    (gaussianCoeff m A k v.1 * fourier k (v.2:UnitAddCircle))) ?_ hsum ?_
  · intro k
    apply Continuous.continuousOn
    apply continuous_const.mul
    apply Continuous.mul
    · exact Continuous.comp (continuous_iff_continuousAt.mpr (fun x => (gaussianCoeff_deriv m hm A k x).continuousAt)) continuous_fst
    · have hc : Continuous (fun t:ℝ => fourier k (t:UnitAddCircle)) :=
        continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_fourier (1:ℝ) k x).continuousAt)
      exact hc.comp continuous_snd
  · intro k v hv
    have hv' : |v.1| ≤ R := le_of_lt hv
    rw [norm_mul,norm_pow,Complex.norm_intCast,theta_term_norm]
    rw [←Int.cast_abs,←Int.cast_natAbs]
    calc
      _ ≤ (k.natAbs:ℝ)^p * (B*Real.exp (-d*(k.natAbs:ℝ))) :=
        mul_le_mul_of_nonneg_left (gaussianCoeff_uniform_tail m hm A C R v.1 k hA hv') (by positivity)
      _ = _ := by ring

theorem theta_continuous (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k, ‖A k‖ ≤ C) :
    Continuous (fun z : ℝ×ℝ => theta m A z.1 z.2) := by
  simpa only [theta,pow_zero,one_mul] using theta_weighted_continuous m hm A C hA 0

theorem theta_y_partial_continuous (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k, ‖A k‖ ≤ C) :
    Continuous (fun z : ℝ×ℝ => deriv (theta m A z.1) z.2) := by
  have h : (fun z : ℝ×ℝ => deriv (theta m A z.1) z.2) =
      fun z => (2*↑Real.pi*Complex.I) * (∑' k : ℤ, (k:ℂ)^1 *
        (gaussianCoeff m A k z.1 * fourier k (z.2:UnitAddCircle))) := by
    funext z
    rw [(theta_y_deriv m hm A C z.1 z.2 hA).deriv,←tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  rw [h]
  exact continuous_const.mul (theta_weighted_continuous m hm A C hA 1)

theorem theta_x_partial_continuous (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k, ‖A k‖ ≤ C) :
    Continuous (fun z : ℝ×ℝ => deriv (fun x => theta m A x z.2) z.1) := by
  have h : (fun z : ℝ×ℝ => deriv (fun x => theta m A x z.2) z.1) =
      fun z => -(Complex.I * deriv (theta m A z.1) z.2) -
        (2*↑Real.pi*(m:ℂ)*(z.1:ℂ))*theta m A z.1 z.2 := by
    funext z
    have hh := theta_landau m hm A C z.1 z.2 hA
    linear_combination hh
  rw [h]
  exact (continuous_const.mul (theta_y_partial_continuous m hm A C hA)).neg.sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
      (theta_continuous m hm A C hA))

end
end XuGap.MagneticThetaSmooth947
#print axioms XuGap.MagneticThetaSmooth947.theta_weighted_continuous

#print axioms XuGap.MagneticThetaSmooth947.theta_continuous
#print axioms XuGap.MagneticThetaSmooth947.theta_y_partial_continuous
#print axioms XuGap.MagneticThetaSmooth947.theta_x_partial_continuous
