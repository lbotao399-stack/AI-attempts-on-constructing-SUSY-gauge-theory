import ChargeLimit.PressureMetric
import ChargeLimit.PressureWilson

/-! The overlap deficit is controlled by the anti-Hermitian part
of the mass minus one Wilson matrix. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open YM.CF
variable (W : WilsonFrame n)
variable [Nonempty n]

def phase := W.chir * polarity W.H

lemma sign_commutes {X : Op n} (h : Safe X) : polarity X * X = X * polarity X := by
  obtain ⟨U,d,rfl⟩ := spectral_exists X h.self
  rw [polarity_spectral U d h,spectral_mul,spectral_mul,mul_comm (signRoles d)]

lemma phase_unit (h : Safe W.H) : star (phase W) * phase W = 1 := by
  rw [phase,star_mul,W.chirSA.star_eq,h.polar_star.star_eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc W.chir,W.chirSq,one_mul,h.polar_square]

lemma phase_polar (h : Safe W.H) : star (phase W) * W.H0 = star W.H0 * phase W := by
  rw [phase,star_mul,W.chirSA.star_eq,h.polar_star.star_eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc (star W.H0),W.star_H0]
  exact sign_commutes h

theorem deficit (h : Safe W.H) :
    size (W.H0 - star W.H0) ≤ 784 * (Fintype.card n - size W.overlap) := by
  have hb := polar _ _ (phase_polar W h)
  have hm := pow_le_pow_left₀ (norm_nonneg _) (norm_seven W) 2
  have hu := half_sum (phase_unit W h)
  change size W.overlap = _ at hu
  refine hb.trans ?_
  calc
    _ ≤ 4 * 7^2 * size (1 - phase W) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
        (size_nonneg _)
    _ = _ := by rw [hu]; ring

end ChargeLimit.Pressure
