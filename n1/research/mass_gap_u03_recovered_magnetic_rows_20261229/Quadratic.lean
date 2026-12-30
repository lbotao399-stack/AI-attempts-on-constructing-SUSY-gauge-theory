import Recovered.Winding

/-! Exact radius test for two windings together. Both inverse-square factors survive. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
variable {n k : ℕ} [NeZero n] {a b r : ℝ}

def doubleWindow (n : ℕ) (a : ℝ) : Prop :=
  (n:ℝ)^4 ≤ rootedWeight a (2*(n:ℝ))

theorem double_log :
    doubleWindow n a ↔
    4*Real.log n - Real.log (1+2*(n:ℝ)) ≤ a*(2*(n:ℝ)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  unfold doubleWindow rootedWeight
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_exp]
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem single_of_double (h : doubleWindow n a) : window n 1 a := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold window
  norm_num only [Nat.cast_one,one_mul]
  apply le_of_sq_le_sq _ (rootedWeight_nonneg _ _ hn.le)
  rw [← pow_mul]
  refine le_trans h ?_
  rw [rootedWeight,rootedWeight,mul_pow,sq (Real.exp _),← Real.exp_add,
    show a*(2*(n:ℝ)) = a*n+a*n by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (n:ℝ)]) (Real.exp_nonneg _)

theorem double_raise (h : doubleWindow n a) (f : a ≤ b) : doubleWindow n b :=
  double_log.mpr ((double_log.mp h).trans (mul_le_mul_of_nonneg_right f (by positivity)))

theorem double_late (ha : 0 < a) (j : 16 ≤ a^2*n) : doubleWindow n a := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h : (n:ℝ) ≤ Real.exp (a*n/2) := by
    have w := Real.add_one_le_exp (a*n/4)
    calc
      (n:ℝ) ≤ (a*n/4)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right j hn.le]
      _ ≤ (Real.exp (a*n/4))^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [w]) _
      _ = _ := by rw [sq,← Real.exp_add]; congr 1; ring
  apply double_log.mpr
  have t := (Real.log_le_iff_le_exp hn).mpr h
  linarith only [t,Real.log_nonneg (show (1:ℝ) ≤ 1+2*n from le_add_of_nonneg_right (by positivity))]

#print axioms XuGap.MagneticGrid.Recovered.doubleWindow
#print axioms XuGap.MagneticGrid.Recovered.double_log
#print axioms XuGap.MagneticGrid.Recovered.single_of_double
#print axioms XuGap.MagneticGrid.Recovered.double_raise
#print axioms XuGap.MagneticGrid.Recovered.double_late

end XuGap.MagneticGrid.Recovered
end
