import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSchwartz
theorem originalU11CoshInv851 (b:ℝ) : (Real.cosh b)⁻¹≤2*Real.exp (-b) := by
  rw [←one_div (Real.cosh b),Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.cosh_pos b)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Real.exp_pos b)).mpr
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-b)]

theorem originalU11ProfileLow851 {b M E:ℝ}
    (hb:0≤b) (hM:0≤M) (hE:0≤E) (_hlo:M*E≤b^2) :
    0≤Real.cosh (Real.sqrt (b^2-M*E))/Real.cosh b ∧
      Real.cosh (Real.sqrt (b^2-M*E))/Real.cosh b≤1 := by
  constructor
  · positivity
  · have ht : Real.sqrt (b^2-M*E)≤b := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨hb,by nlinarith [mul_nonneg hM hE]⟩
    have hc: Real.cosh (Real.sqrt (b^2-M*E))≤Real.cosh b :=
      Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hb] using ht)
    exact (div_le_one (Real.cosh_pos b)).mpr hc

theorem originalU11ProfileHigh851 {b M E:ℝ}
    (_hhi:b^2≤M*E) :
    |Real.cos (Real.sqrt (M*E-b^2))/Real.cosh b|≤2*Real.exp (-b) := by
  rw [abs_div,abs_of_pos (Real.cosh_pos b),div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
    (inv_nonneg.mpr (Real.cosh_pos b).le)).trans (by simpa using originalU11CoshInv851 b)

/-- Explicit finite bound for the cubic damping versus the square-root
growth. The residual exp(-c u³/2) integrates against every fixed power. -/
theorem originalU11ProfileDerivativeBudget851 {M c u:ℝ}
    (_hM:0≤M) (hc:0<c) (hu:0≤u) :
    Real.sqrt M*u^2-c*u^3/2≤16*(Real.sqrt M)^3/c^2 := by
  by_cases h : u≤4*Real.sqrt M/c
  · have h0:0≤4*Real.sqrt M/c:=by positivity
    have h2:u^2≤(4*Real.sqrt M/c)^2:=pow_le_pow_left₀ hu h _
    have hm:=mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg M)
    calc
      _≤Real.sqrt M*u^2:=by nlinarith [mul_nonneg hc.le (pow_nonneg hu 3)]
      _≤Real.sqrt M*(4*Real.sqrt M/c)^2:=hm
      _=_:=by ring
  · have hl : 4*Real.sqrt M < c*u := by
      have hh := (div_lt_iff₀ hc).mp (lt_of_not_ge h)
      nlinarith
    have hh:=mul_le_mul_of_nonneg_right (show Real.sqrt M≤c*u/2 by nlinarith [Real.sqrt_nonneg M]) (sq_nonneg u)
    have hnonpos:Real.sqrt M*u^2-c*u^3/2≤0:=by nlinarith
    exact hnonpos.trans (by positivity)

#print axioms originalU11CoshInv851
#print axioms originalU11ProfileLow851
#print axioms originalU11ProfileHigh851
#print axioms originalU11ProfileDerivativeBudget851
end XuGap.NativeSchwartz
