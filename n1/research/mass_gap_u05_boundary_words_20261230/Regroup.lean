import BoundaryWords.Triangle
import BoundaryWords.Summable

/-! All nonconstant harmonics have negative total coefficients in the action. The diagonal contributes nothing to a connected insertion. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SignScalarU01
open ThermalWords Finset
variable {d i j k l : ℕ} {B : ℝ}
variable {F : ℕ → ℝ} {u : ℝ}

def signedRead (u : ℝ) (d : ℕ) (F : ℕ → ℝ) :=
  u/2 * (4 * ∑ i ∈ range (d+1), ∑ j ∈ range (d+1),
    weightMode i * weightMode j * F (Nat.dist i j))

theorem grouped (h : F 0 = 0) (u : ℝ) (d : ℕ) :
    signedRead u d F = -(4*u) * ∑ j ∈ range d, spectralWeight d j * F (j+1) := by
  let f (i j : ℕ) := weightMode i * weightMode j * F (Nat.dist i j)
  have e (i j : ℕ) : f i j = f j i := by
    unfold f
    rw [Nat.dist_comm,mul_comm (weightMode i)]
  have t (i : ℕ) : f i i = 0 := by simp [f,h]
  have a (j i : ℕ) : Nat.dist (j+1+i) i = j+1 := by unfold Nat.dist; omega
  have v : tiers f d = -(∑ j ∈ range d, spectralWeight d j * F (j+1)) := by
    simp only [tiers,f,a,spectralWeight,neg_mul,sum_neg_distrib,neg_neg,sum_mul]
  unfold signedRead
  rw [symmetric_tiers e t,v]
  ring

theorem spectral_area (d : ℕ) :
    ∑ j ∈ range d, spectralWeight d j * (((j+1:ℕ):ℝ)+1) ≤ 4 := by
  calc
    _ ≤ ∑ j ∈ range d, 4 * nonconstant (j+1) := by
      refine sum_le_sum fun j hj => ?_
      refine (mul_le_mul_of_nonneg_right (band_weights (mem_range.mp hj)).2 (by positivity)).trans ?_
      rw [leading,mul_assoc,mul_comm 4]
      exact mul_le_mul_of_nonneg_left (range_weight _) (nonconstant_nn _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by norm_num) (tail_total d)

#print axioms BoundaryWords.signedRead
#print axioms BoundaryWords.grouped
#print axioms BoundaryWords.spectral_area

end BoundaryWords
end
