import Su2Mass.Monotone
import Su2Mass.Data

/-! Both terms of the quotient difference retain the integrated denominators. The positive lower bound is on the partition, with no restriction on the massless coefficient of a gauge field. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

theorem ratio_difference {x y : ℂ} {p q z A B C : ℝ}
    (hz : 0 < z) (hp : z ≤ p) (hq : z ≤ q)
    (hd : ‖x-y‖ ≤ A) (hy : ‖y‖ ≤ B) (he : |p-q| ≤ C) :
    ‖x/(p:ℂ) - y/(q:ℂ)‖ ≤ A/z + B * (C/(z*z)) := by
  have hp' := hz.trans_le hp
  have hq' := hz.trans_le hq
  have h : x/(p:ℂ) - y/(q:ℂ) =
      (x-y)/(p:ℂ) + y * (((q-p:ℝ):ℂ) / ((p*q:ℝ):ℂ)) := by
    have h₁ := Complex.ofReal_ne_zero.mpr hp'.ne'
    have h₂ := Complex.ofReal_ne_zero.mpr hq'.ne'
    rw [Complex.ofReal_mul,Complex.ofReal_sub]
    field_simp
    ring
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_mul,norm_div,Complex.norm_of_nonneg hp'.le,
    Complex.norm_of_nonneg (mul_pos hp' hq').le,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact add_le_add (div_le_div₀ ((norm_nonneg _).trans hd) hd hz hp)
    (mul_le_mul hy (div_le_div₀ ((abs_nonneg _).trans he) he (mul_pos hz hz)
      (mul_le_mul hp hq hz.le hp'.le))
      (by positivity) ((norm_nonneg _).trans hy))

end XuGap.Su2Construction
end
