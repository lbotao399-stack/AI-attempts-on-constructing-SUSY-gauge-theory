import XuGap.WardGramShifted
import XuGap.WardGramEndpoint
import XuGap.SeaLaw

/-!
# The first pressure is an ordinary positive mass

The scalar depends on the lattice size. It will be kept in the
normalization throughout, even when every tested direction has
unit height.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
namespace XuGap.WardResolvent

def factor (N : ℕ) (t : ℝ) :=
  (Real.sqrt (Real.sqrt (1+t^2)))^N

theorem factor_pos (N : ℕ) (t : ℝ) : 0 < factor N t := by
  unfold factor
  positivity

theorem factor_four (N : ℕ) (t : ℝ) : factor N t ^ 4 = (1+t^2)^N := by
  rw [factor, ← pow_mul, mul_comm N, pow_mul,
    show (4:ℕ) = 2 * 2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

theorem fourth {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (t : ℝ) :
    pressure A 1 t ^ 4 = ‖(smooth A 1 t).det‖ := by
  rw [pressure,mul_one,Real.rpow_inv_natCast_pow (norm_nonneg _) (by decide)]

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m t : ℝ)

theorem actual_shift (hu : gaugeDensity β U ≠ 0) :
    pressure (kernel U m) 1 t = factor (slotCount n) t *
      pressure (kernel U (testMass m t)) 1 0 := by
  have h : pressure (kernel U m) 1 t ^ 4 = (factor (slotCount n) t *
      pressure (kernel U (testMass m t)) 1 0)^4 := by
    rw [fourth, testMass_normal β U hu, Matrix.det_smul, norm_mul,norm_pow,
      Complex.norm_real, Real.norm_eq_abs,abs_of_pos (by positivity),
      mul_pow,factor_four,fourth]
    simp [smooth]
  exact le_antisymm
    (le_of_pow_le_pow_left₀ (by decide)
      (mul_nonneg (factor_pos _ _).le (pressure_nonneg _ _ _)) h.le)
    (le_of_pow_le_pow_left₀ (by decide) (pressure_nonneg _ _ _) h.ge)

theorem shift_density (e : Even n) :
    density β m 1 t U = factor (slotCount n) t *
      Measured.Sea.density β (testMass m t) U := by
  by_cases hu : gaugeDensity β U = 0
  · simp [density,Measured.Sea.density,hu]
  have hs : 0 ≤ testMass m t := Real.sqrt_nonneg _
  have h : density β (testMass m t) 1 0 U =
      Measured.Sea.density β (testMass m t) U := by
    apply Complex.ofReal_injective
    rw [zero_cast β U _ e hs Nat.one_pos,Measured.Sea.density_cast β _ e]
  rw [← h,density,actual_shift β U _ _ hu,mul_left_comm,density]

#print axioms XuGap.WardResolvent.factor
#print axioms XuGap.WardResolvent.factor_pos
#print axioms XuGap.WardResolvent.factor_four
#print axioms XuGap.WardResolvent.fourth
#print axioms XuGap.WardResolvent.actual_shift
#print axioms XuGap.WardResolvent.shift_density

end XuGap.WardResolvent
