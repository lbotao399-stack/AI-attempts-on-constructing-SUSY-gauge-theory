import SeaRows.Integrable
import Mathlib.Algebra.QuadraticDiscriminant

/-! Averaging one nonnegative quadratic form keeps the original normalization, even if the second row vanishes on part of the support. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

open MeasureTheory
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

theorem quadratic {m x a b : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : m * x ^ 2 ≤ a*b) (t : ℝ) : 0 ≤ m*b*(t*t) + (-2*m*x)*t + a := by
  rcases hb.eq_or_lt with hz | hp
  · subst b
    have q : x = 0 := by
      by_contra hx
      exact not_le.mpr (mul_pos hm (sq_pos_of_ne_zero hx)) (h.trans_eq (mul_zero _))
    simpa only [q,mul_zero,zero_mul,add_zero,zero_add] using ha
  apply nonneg_of_mul_nonneg_right _ hp
  nlinarith only [h,mul_nonneg hm.le (sq_nonneg (b*t-x))]

include hs in
theorem average_sq {X A B : Field s → ℝ}
    (ix : Integrable (fun U => sea s U * X U) (links s))
    (ia : Integrable (fun U => sea s U * A U) (links s))
    (ib : Integrable (fun U => sea s U * B U) (links s))
    (a : ∀ U, Active s.reference.beta U s.mass → 0 ≤ A U)
    (b : ∀ U, Active s.reference.beta U s.mass → 0 ≤ B U)
    (e : ∀ U, Active s.reference.beta U s.mass → s.mass * X U ^ 2 ≤ A U * B U) :
    s.mass * bracket s X ^ 2 ≤ bracket s A * bracket s B := by
  have hm := residual_mass_pos s hs
  have h : ∀ t : ℝ, 0 ≤ s.mass * bracket s B * (t*t) +
      (-2*s.mass*bracket s X) * t + bracket s A := by
    intro t
    have p : 0 ≤ ∫ U, (s.mass*(t*t)) * (sea s U * B U) +
        (-2*s.mass*t) * (sea s U * X U) + sea s U * A U ∂links s := by
      apply integral_nonneg
      intro U
      by_cases he : sea s U = 0
      · simp [he]
      have hu := sea_active s hs he
      have hq := mul_nonneg (sea_nonneg s hs U) (quadratic hm (a U hu) (b U hu) (e U hu) t)
      simp only [Pi.zero_apply]
      linarith only [hq]
    rw [integral_add ((ib.const_mul (s.mass*(t*t))).add'' (ix.const_mul (-2*s.mass*t))) ia,
      integral_add (ib.const_mul (s.mass*(t*t))) (ix.const_mul (-2*s.mass*t)),integral_const_mul,integral_const_mul] at p
    unfold bracket
    convert div_nonneg p (stage_positive s hs).le using 1
    ring
  have hd := discrim_le_zero h
  unfold discrim at hd
  apply le_of_mul_le_mul_left _ (show 0 < 4*s.mass from by positivity)
  linarith only [hd]

#print axioms XuGap.SeaRows.quadratic
#print axioms XuGap.SeaRows.average_sq

end XuGap.SeaRows
