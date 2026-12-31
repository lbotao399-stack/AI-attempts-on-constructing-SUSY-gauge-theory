import ThermalWords.AbsoluteWeights

/-! Every positive-index square-root coefficient is nonpositive and its absolute value decreases. -/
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

theorem sign_decreases (i : ℕ) : signCoeff (i+1) ≤ signCoeff i := by
  rw [signCoeff]
  apply mul_le_of_le_one_left (c_nn i)
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem increment (i : ℕ) :
    nonconstant (i+1) = signCoeff i / (2*((i:ℝ)+1)) := by
  rw [coeff_step,signCoeff]
  field_simp
  ring

theorem decreasing_tail : Antitone (fun i => nonconstant (i+1)) := by
  apply antitone_nat_of_succ_le
  intro i
  dsimp only
  rw [increment (i+1),increment]
  exact div_le_div₀ (c_nn i) (sign_decreases i) (by positivity)
    (by push_cast; linarith)

theorem nonconstant_nn (i : ℕ) : 0 ≤ nonconstant i := by
  unfold nonconstant
  split
  · exact le_rfl
  · exact abs_nonneg _

theorem smaller (h : 0 < k) (i : ℕ) : nonconstant (k+i) ≤ nonconstant k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.succ_add]
    exact decreasing_tail (Nat.le_add_right _ _)

theorem initial_weight : weightMode 0 = 1 := by
  simp [weightMode,radicalCoeff,diffSeq,signCoeff,delay]

theorem tail_weight (h : 0 < i) : weightMode i = -(nonconstant i * radius^i) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [weightMode,radicalCoeff,diffSeq,delay,coeff_step,← neg_mul,neg_sub]

#print axioms BoundaryWords.sign_decreases
#print axioms BoundaryWords.increment
#print axioms BoundaryWords.decreasing_tail
#print axioms BoundaryWords.nonconstant_nn
#print axioms BoundaryWords.smaller
#print axioms BoundaryWords.initial_weight
#print axioms BoundaryWords.tail_weight

end BoundaryWords
end
