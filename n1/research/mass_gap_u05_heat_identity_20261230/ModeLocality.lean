import ThermalWords.ModeBound
import ThermalWords.AbsoluteWeights

/-! At fixed frequency, equality inside the torus neighborhood is exact. Higher frequencies have exponentially small total weight. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
variable {n : ℕ} [NeZero n] {U : Config n} {β u m : ℝ}
open XuGap.ActualU1SignScalarU01
variable {d k l : ℕ} {x : Site n} {V : Config n} {β' : ℝ}

theorem cutCell_bound (s : gaugeDensity β U ≠ 0) (x : Site n) (d : ℕ) :
    |cutCell d x U| ≤ 192 := by
  rw [cutCell,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have f (i j : ℕ) :
      |weightMode i * weightMode j * modeCell (Nat.dist i j) x U| ≤
      |radicalCoeff i| * |radicalCoeff j| * 12 := by
    rw [abs_mul]
    have e := weight_bound i j (Nat.zero_le _)
    rw [pow_zero,mul_one] at e
    exact mul_le_mul e (modeCell_bound s _ _) (abs_nonneg _) (by positivity)
  have a := weighted_bound (by norm_num : (0:ℝ) ≤ 12) d f
  linarith

theorem mode_pair (s : gaugeDensity β U ≠ 0) (v : gaugeDensity β' V ≠ 0)
    (e : sameBall l x U V) (i j : ℕ) :
    |weightMode i * weightMode j * (modeCell (Nat.dist i j) x U - modeCell (Nat.dist i j) x V)| ≤
      |radicalCoeff i| * |radicalCoeff j| * (radius^(l+1) * 24) := by
  have hp : 0 ≤ radius := by norm_num [radius]
  by_cases h : Nat.dist i j ≤ l
  · rw [mode_local e h,sub_self,mul_zero,abs_zero]
    positivity
  have a : l+1 ≤ i+j := by unfold Nat.dist at h; omega
  have b := (abs_sub _ _).trans (add_le_add (modeCell_bound s (Nat.dist i j) x)
    (modeCell_bound v (Nat.dist i j) x))
  rw [abs_mul,← mul_assoc _ (radius^(l+1)) 24]
  exact mul_le_mul (weight_bound i j a) (b.trans (by norm_num)) (abs_nonneg _) (by positivity)

#print axioms ThermalWords.cutCell_bound
#print axioms ThermalWords.mode_pair

end ThermalWords
end
