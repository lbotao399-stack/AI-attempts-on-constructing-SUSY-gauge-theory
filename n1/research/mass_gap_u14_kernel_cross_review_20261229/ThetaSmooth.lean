import XuGap.NativeMagneticNeutralLift947

/-! # The theta perturbation of the magnetic reference is smooth to all orders -/
noncomputable section
namespace XuGap.MagneticKernel
open Complex Filter Topology
open scoped ContDiff
open XuGap.MagneticTheta947 XuGap.MagneticLandauFourierSynthesis947
open XuGap.MagneticGroundFrame947 XuGap.MagneticGroundCover947
open XuGap.NativeMagneticNeutralLift947

theorem jacobi_smooth {τ : ℂ} (h : 0 < τ.im) : ContDiff ℝ ∞ (fun z => jacobiTheta₂ z τ) := by
  have d : Differentiable ℂ (fun z => jacobiTheta₂ z τ) :=
    fun z => differentiableAt_jacobiTheta₂_fst z h
  exact (d.contDiff (n:=∞)).restrict_scalars ℝ

/-- The residue zero theta section is a Gaussian times the Jacobi theta function. -/
theorem theta_jacobi (m : ℕ) [NeZero m] (x y : ℝ) :
    theta m (amplitude m 0) x y =
      (Real.exp (-(Real.pi*m)*x^2) : ℂ) *
        jacobiTheta₂ (m*y-I*(m*x)) (I*m) := by
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hz : (m:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  let f : ℤ → ℂ := fun k => gaussianCoeff m (amplitude m 0) k x * fourier k (y : UnitAddCircle)
  have inj : Function.Injective (fun k : ℤ => (m:ℤ)*k) := mul_right_injective₀ hz
  have sup : Function.support f ⊆ Set.range (fun k : ℤ => (m:ℤ)*k) := by
    intro k hk
    by_contra q
    apply hk
    have r : ¬ k % (m:ℤ) = 0 := fun a => q ⟨k/m,by
      simpa using Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero a)⟩
    have d : ¬ (m:ℤ) ∣ k := fun a => r (Int.emod_eq_zero_of_dvd a)
    simp [f,gaussianCoeff,amplitude,d]
  rw [theta,← inj.tsum_eq sup,jacobiTheta₂,← tsum_mul_left]
  apply tsum_congr
  intro k
  have a : amplitude m 0 ((m:ℤ)*k) = 1 := by simp [amplitude]
  simp only [f,gaussianCoeff,a,jacobiTheta₂_term,fourier_coe_apply]
  rw [Complex.real_smul,mul_one,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem normalized_smooth (m : ℕ) [NeZero m] : ContDiff ℝ ∞ (normalizedTheta m 0) := by
  have t : 0 < (I*(m:ℂ)).im := by simpa using Nat.pos_of_ne_zero (NeZero.ne m)
  have a : ContDiff ℝ ∞ (fun z : ℝ×ℝ => (m*z.2-I*(m*z.1) : ℂ)) :=
    (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)).sub
      (contDiff_const.mul (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)))
  have b : ContDiff ℝ ∞ (fun z : ℝ×ℝ => (Real.exp (-(Real.pi*m)*z.1^2) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.pow 2)).exp
  have c : normalizedTheta m 0 = fun z : ℝ×ℝ =>
      (((Real.sqrt (XuGap.MagneticGroundProjection947.groundNormSq m))⁻¹:ℝ):ℂ) *
        ((Real.exp (-(Real.pi*m)*z.1^2) : ℂ) * jacobiTheta₂ (m*z.2-I*(m*z.1)) (I*m)) :=
    funext fun z => by rw [normalizedTheta,theta_jacobi]
  rw [c]
  exact contDiff_const.mul (b.mul ((jacobi_smooth t).comp a))

theorem perturb_smooth : ContDiff ℝ ∞ perturbPhi := by
  have p (i j : Fin 4) : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (x i,x j)) :=
    (contDiff_apply ℝ ℝ i).prodMk (contDiff_apply ℝ ℝ j)
  exact ((normalized_smooth 1).comp (p 0 1)).mul ((normalized_smooth 2).comp (p 2 3))

end XuGap.MagneticKernel
end
#print axioms XuGap.MagneticKernel.perturb_smooth
