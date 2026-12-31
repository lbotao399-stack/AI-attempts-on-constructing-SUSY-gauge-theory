import BoundaryWords.Decreasing

/-! The interior terms in a fixed nonzero frequency are nonnegative and together use at most 49/64 of the first term. -/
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

theorem tail_total (d : ℕ) : ∑ i ∈ range d, nonconstant (i+1) ≤ 1 := by
  have h := mass_telescopes d
  rw [sum_range_succ',show nonconstant 0 = 0 by simp [nonconstant],add_zero] at h
  exact h.trans_le (sub_le_self _ (c_nn d))

def leading (k : ℕ) := nonconstant k * radius^k

theorem lead_nonneg (k : ℕ) : 0 ≤ leading k :=
  mul_nonneg (nonconstant_nn _) (pow_nonneg (by norm_num [radius]) _)

theorem tail_pair (e : 0 < i) (h : 0 < k) :
    0 ≤ weightMode (k+i) * weightMode i ∧
    weightMode (k+i) * weightMode i ≤ 49/64 * leading k * nonconstant i := by
  rw [tail_weight e,tail_weight (show 0 < k+i by omega),neg_mul_neg,pow_add]
  have b := nonconstant_nn (k+i)
  have a := nonconstant_nn i
  have t : 0 ≤ radius := by norm_num [radius]
  refine ⟨by positivity,?_⟩
  have u : radius^i * radius^i ≤ 49/64 := by
    rw [← pow_add]
    exact (pow_le_pow_of_le_one t (by norm_num [radius]) (show 2 ≤ i+i by omega)).trans
      (by norm_num [radius])
  calc
    _ = radius^i * radius^i * (nonconstant (k+i) * radius^k) * nonconstant i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul u
      (mul_le_mul_of_nonneg_right (smaller h i) (by positivity)) (by positivity) (by norm_num)) a

#print axioms BoundaryWords.tail_total
#print axioms BoundaryWords.leading
#print axioms BoundaryWords.lead_nonneg
#print axioms BoundaryWords.tail_pair

end BoundaryWords
end
