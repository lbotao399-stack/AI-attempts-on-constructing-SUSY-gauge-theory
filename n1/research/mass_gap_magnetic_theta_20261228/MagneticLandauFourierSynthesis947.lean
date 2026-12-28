import Mathlib

namespace XuGap.MagneticLandauFourierSynthesis947
noncomputable section

/-- The exact shifted Fourier Gaussian coefficient. A is the m-periodic
residue amplitude vector evaluated at the integer mode. -/
def gaussianCoeff (m : ℕ) (A : ℤ→ℂ) (k : ℤ) (x : ℝ) : ℂ :=
  Real.exp (-(Real.pi*(m:ℝ))*(x-(k:ℝ)/(m:ℝ))^2) • A k

/-- Compact x-window exponential tail, uniform in the Fourier momentum.
This quantitative bound pays every finite y derivative. -/
theorem gaussianCoeff_uniform_tail
    (m : ℕ) (hm : 0 < m) (A : ℤ→ℂ) (C R x : ℝ) (k : ℤ)
    (hA : ∀ k, ‖A k‖ ≤ C) (hx : |x| ≤ R) :
    ‖gaussianCoeff m A k x‖ ≤
      (Real.exp (Real.pi*(m:ℝ)*R^2)*C) *
        Real.exp (-(Real.pi/(2*(m:ℝ)))*(k.natAbs:ℝ)) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hx2 : x^2 ≤ R^2 := by
    have h := abs_nonneg x
    nlinarith [sq_abs x]
  have hkInt : (k.natAbs:ℤ) ≤ k^2 := by
    rw [←Int.natAbs_sq,pow_two]
    exact_mod_cast Nat.le_mul_self k.natAbs
  have hk : (k.natAbs:ℝ) ≤ (k:ℝ)^2 := by
    have ha : (k.natAbs:ℝ) ≤ (k.natAbs:ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast Nat.le_mul_self k.natAbs
    have hsq : (k.natAbs:ℝ)^2 = (k:ℝ)^2 := by
      rw [Int.cast_natAbs,Int.cast_abs,sq_abs]
    rwa [hsq] at ha
  have hq : ((k:ℝ)/(m:ℝ))^2/2-x^2 ≤ (x-(k:ℝ)/(m:ℝ))^2 := by
    nlinarith [sq_nonneg ((k:ℝ)/(m:ℝ)-2*x)]
  have htail : -(Real.pi*(m:ℝ))*(x-(k:ℝ)/(m:ℝ))^2 ≤
      Real.pi*(m:ℝ)*R^2-(Real.pi/(2*(m:ℝ)))*(k.natAbs:ℝ) := by
    calc
      _ ≤ -(Real.pi*(m:ℝ))*(((k:ℝ)/(m:ℝ))^2/2-x^2) :=
        mul_le_mul_of_nonpos_left hq (neg_nonpos.mpr (by positivity))
      _ = Real.pi*(m:ℝ)*x^2-(Real.pi/(2*(m:ℝ)))*(k:ℝ)^2 := by
        field_simp [hm'.ne']
        ring_nf
      _ ≤ _ := sub_le_sub
        (mul_le_mul_of_nonneg_left hx2 (by positivity))
        (mul_le_mul_of_nonneg_left hk (by positivity))
  unfold gaussianCoeff
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (Real.pi*(m:ℝ)*R^2-(Real.pi/(2*(m:ℝ)))*(k.natAbs:ℝ))*C :=
      mul_le_mul (Real.exp_le_exp.mpr htail) (hA k) (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring_nf

/-- Summability of all polynomially weighted integer exponential tails. -/
theorem int_poly_exp_summable (p : ℕ) (d : ℝ) (hd : 0 < d) :
    Summable (fun k : ℤ => (k.natAbs:ℝ)^p * Real.exp (-d*(k.natAbs:ℝ))) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using Real.summable_pow_mul_exp_neg_nat_mul p hd

/-- Absolute summability of the actual Gaussian Fourier coefficient, even
after multiplication by any fixed power of |k|. This is the quantitative
normal-convergence donor for reconstructing the magnetic theta section. -/
theorem gaussianCoeff_poly_summable
    (m : ℕ) (hm : 0 < m) (A : ℤ→ℂ) (C x : ℝ)
    (hA : ∀ k, ‖A k‖ ≤ C) (p : ℕ) :
    Summable (fun k : ℤ => (k.natAbs:ℝ)^p * ‖gaussianCoeff m A k x‖) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let d := Real.pi/(2*(m:ℝ))
  let B := Real.exp (Real.pi*(m:ℝ)*|x|^2)*C
  have hs := (int_poly_exp_summable p d (by dsimp [d]; positivity)).mul_left B
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ hs
  intro k
  calc
    _ ≤ (k.natAbs:ℝ)^p*(B*Real.exp (-d*(k.natAbs:ℝ))) :=
      mul_le_mul_of_nonneg_left (gaussianCoeff_uniform_tail m hm A C |x| x k hA le_rfl) (by positivity)
    _ = _ := by ring_nf

/-- Continuous theta-series at each x on the actual unit y-circle. The
series converges in C(S¹,ℂ), not just in L². -/
theorem gaussian_fourier_continuous_summable
    (m : ℕ) (hm : 0 < m) (A : ℤ→ℂ) (C x : ℝ)
    (hA : ∀ k, ‖A k‖ ≤ C) :
    Summable (fun k : ℤ => gaussianCoeff m A k x •
      (fourier k : C(UnitAddCircle,ℂ))) := by
  apply Summable.of_norm
  have he (k : ℤ) :
      ‖gaussianCoeff m A k x • (fourier k : C(UnitAddCircle,ℂ))‖ =
        ‖gaussianCoeff m A k x‖ := by
    calc
      _ = ‖gaussianCoeff m A k x‖ * ‖(fourier k : C(UnitAddCircle,ℂ))‖ :=
        norm_smul (gaussianCoeff m A k x) (fourier k : C(UnitAddCircle,ℂ))
      _ = _ := by rw [fourier_norm,mul_one]
  have hs : Summable (fun k : ℤ => ‖gaussianCoeff m A k x‖) := by
    simpa using gaussianCoeff_poly_summable m hm A C x hA 0
  exact hs.congr (fun k => (he k).symm)


open MeasureTheory

/-- Inverse Fourier series in the continuous unit-circle space actually
has the prescribed Gaussian coefficients, not merely some L² representative.
This uses the exact Fourier basis read as a bounded linear functional. -/
theorem gaussian_synthesis_coeff
    (m : ℕ) (hm : 0 < m) (A : ℤ→ℂ) (C x : ℝ)
    (hA : ∀ k, ‖A k‖ ≤ C) (k : ℤ) :
    fourierCoeff (⇑(∑' i : ℤ, gaussianCoeff m A i x •
      (fourier i : C(UnitAddCircle,ℂ)))) k = gaussianCoeff m A k x := by
  let read : C(UnitAddCircle,ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (@fourierBasis 1 _ k)).comp
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ)
  have hread (f : C(UnitAddCircle,ℂ)) : read f = fourierCoeff f k := by
    unfold read
    rw [ContinuousLinearMap.comp_apply,innerSL_apply,←fourierBasis.repr_apply_apply,
      fourierBasis_repr, fourierCoeff_toLp]
  have hmon (i : ℤ) : read (fourier i) = if i=k then 1 else 0 := by
    change innerSL ℂ (@fourierBasis 1 _ k) (@fourierLp 1 _ 2 _ i) = _
    rw [innerSL_apply,coe_fourierBasis]
    have hh := (orthonormal_iff_ite.mp (@orthonormal_fourier 1 _)) k i
    rw [hh]
    by_cases h : i=k
    · simp [h]
    · simp [h,Ne.symm h]
  rw [←hread,read.map_tsum (gaussian_fourier_continuous_summable m hm A C x hA)]
  rw [←tsum_ite_eq k (gaussianCoeff m A k x)]
  apply tsum_congr
  intro i
  rw [map_smul,hmon]
  split_ifs with hi
  · simp [hi,smul_eq_mul]
  · simp [hi]
end
end XuGap.MagneticLandauFourierSynthesis947

#print axioms XuGap.MagneticLandauFourierSynthesis947.gaussianCoeff_uniform_tail
#print axioms XuGap.MagneticLandauFourierSynthesis947.int_poly_exp_summable
#print axioms XuGap.MagneticLandauFourierSynthesis947.gaussianCoeff_poly_summable
#print axioms XuGap.MagneticLandauFourierSynthesis947.gaussian_fourier_continuous_summable

#print axioms XuGap.MagneticLandauFourierSynthesis947.gaussian_synthesis_coeff
