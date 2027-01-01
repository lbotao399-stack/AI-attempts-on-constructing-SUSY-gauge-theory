import BoundaryWords.PairTail

/-! After grouping equal distances the coefficient in front of each nonconstant mode has one sign. -/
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

def spectralWeight (d j : ℕ) :=
  -(∑ i ∈ range (d-j), weightMode (j+1+i) * weightMode i)

theorem band_weights (g : j < d) :
    15/64 * leading (j+1) ≤ spectralWeight d j ∧
    spectralWeight d j ≤ leading (j+1) := by
  let f (i : ℕ) := weightMode (j+1+(i+1)) * weightMode (i+1)
  let m := d-j-1
  have e : 0 ≤ ∑ i ∈ range m, f i :=
    sum_nonneg fun _ _ => (tail_pair (Nat.succ_pos _) (Nat.succ_pos _)).1
  have a : (∑ i ∈ range m, f i) ≤ 49/64 * leading (j+1) := by
    calc
      _ ≤ ∑ i ∈ range m, 49/64 * leading (j+1) * nonconstant (i+1) :=
        sum_le_sum fun i _ => (tail_pair (Nat.succ_pos i) (Nat.succ_pos j)).2
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (lead_nonneg _)) (tail_total _)
  have b : spectralWeight d j = leading (j+1) - ∑ i ∈ range m, f i := by
    rw [spectralWeight,show d-j=m+1 by omega,sum_range_succ',Nat.add_zero,initial_weight,
      mul_one,tail_weight (show 0 < j+1 by omega)]
    unfold f leading
    ring
  rw [b]
  constructor <;> linarith

theorem spectral_nonneg (g : j < d) : 0 ≤ spectralWeight d j :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 15/64) (lead_nonneg _)).trans (band_weights g).1

#print axioms BoundaryWords.spectralWeight
#print axioms BoundaryWords.band_weights
#print axioms BoundaryWords.spectral_nonneg

end BoundaryWords
end
