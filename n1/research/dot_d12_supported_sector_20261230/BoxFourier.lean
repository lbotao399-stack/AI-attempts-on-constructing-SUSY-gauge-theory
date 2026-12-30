import SpectralAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open scoped Topology BigOperators
open Filter MeasureTheory
namespace DotD12Box

/-- The exact normalized centered one-dimensional Fourier integral. -/
theorem centered_box (R p : ℝ) (hR : R ≠ 0) :
    (2 * (R : ℂ))⁻¹ * (∫ t in -R..R, Complex.exp ((t * p : ℝ) * Complex.I))
    = (Real.sinc (R * p) : ℂ) := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  by_cases hp : p = 0
  · subst p
    simp [hR, intervalIntegral.integral_const, Algebra.smul_def]
    field_simp [hRc] <;> ring
  · have h := intervalIntegral.integral_comp_mul_right
        (f := fun t : ℝ => Complex.exp (t * Complex.I))
        (a := -R) (b := R) hp
    rw [neg_mul] at h
    rw [h, integral_exp_mul_I_eq_sinc, Algebra.smul_def]
    push_cast
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp
    field_simp [hRc, hpc]
    rfl

/-- A shift of the interval contributes precisely a unit-modulus phase. -/
theorem shifted_box (c R p : ℝ) (hR : R ≠ 0) :
    (2 * (R : ℂ))⁻¹ * (∫ t in (c-R)..(c+R), Complex.exp ((t * p : ℝ) * Complex.I))
    = Complex.exp ((c * p : ℝ) * Complex.I) * (Real.sinc (R*p) : ℂ) := by
  have heq :
      (∫ t in (c-R)..(c+R), Complex.exp ((t * p : ℝ) * Complex.I)) =
      ∫ t in -R..R, Complex.exp (((t+c)*p : ℝ) * Complex.I) := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ => Complex.exp ((t * p : ℝ) * Complex.I))
      (a := -R) (b := R) c
    convert h.symm using 1 <;> ring
  rw [heq]
  have hfun : (fun t : ℝ => Complex.exp (((t+c)*p : ℝ) * Complex.I)) =
      fun t : ℝ => Complex.exp ((c*p : ℝ) * Complex.I) *
        Complex.exp ((t*p : ℝ) * Complex.I) := by
    funext t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm ((2 * (R : ℂ))⁻¹), mul_assoc, centered_box R p hR]

/-- Exact centers for Q_R at R=2n: n, 7n, n, n. The signs of momentum
are contained in p; both U and U⁻¹ are obtained by p ↦ -p. -/
noncomputable def center (n : ℕ) (i : Fin 4) : ℝ :=
  if i = 1 then 7 * (n : ℝ) else n

noncomputable def coefficient (n : ℕ) (p : Fin 4 → ℝ) : ℂ :=
  ∏ i, Complex.exp ((center n i * p i : ℝ) * Complex.I) *
    (Real.sinc ((n : ℝ) * p i) : ℂ)

theorem coefficient_zero (n : ℕ) : coefficient n 0 = 1 := by
  simp [coefficient]

theorem coefficient_norm (n : ℕ) (p : Fin 4 → ℝ) :
    ‖coefficient n p‖ = DotD12Spectral.amplitude n p := by
  unfold coefficient DotD12Spectral.amplitude
  rw [norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [norm_mul, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs]

theorem coefficient_measurable (n : ℕ) : Measurable (coefficient n) := by
  have hc : Continuous (coefficient n) := by
    unfold coefficient
    apply continuous_finset_prod
    intro i _
    apply Continuous.mul
    · fun_prop
    · apply Complex.continuous_ofReal.comp
      exact Real.continuous_sinc.comp (continuous_const.mul (continuous_apply i))
  exact hc.measurable

/-- Via the exact constituent interval formulas, the normalized
separable box Fourier coefficient is the one used in the spectral proof. -/
theorem coefficient_product_integrals (n : ℕ) (hn : n ≠ 0) (p : Fin 4 → ℝ) :
    coefficient n p =
      ∏ i, (2 * (n : ℂ))⁻¹ *
        (∫ t in (center n i - n)..(center n i + n),
          Complex.exp ((t * p i : ℝ) * Complex.I)) := by
  unfold coefficient
  apply Finset.prod_congr rfl
  intro i _
  exact (shifted_box (center n i) n (p i) (by exact_mod_cast hn)).symm

theorem actual_coefficient_spectral_limit
    (ν : Measure (Fin 4 → ℝ)) [IsFiniteMeasure ν] :
    Tendsto (fun n => ∫ p, ‖coefficient n p -
      ({0} : Set (Fin 4 → ℝ)).indicator (fun _ => (1 : ℂ)) p‖ ^ 2 ∂ν)
      atTop (𝓝 0) :=
  DotD12Spectral.spectral_l2_limit ν coefficient coefficient_measurable coefficient_zero
    (fun n p => (coefficient_norm n p).le)

end DotD12Box
#print axioms DotD12Box.centered_box
#print axioms DotD12Box.shifted_box
#print axioms DotD12Box.coefficient_norm
#print axioms DotD12Box.coefficient_measurable
#print axioms DotD12Box.coefficient_product_integrals
#print axioms DotD12Box.actual_coefficient_spectral_limit
