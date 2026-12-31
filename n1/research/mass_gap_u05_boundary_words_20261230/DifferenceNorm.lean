import BoundaryWords.Hopping

/-! Absolute row sums of iterated Wilson differences are bounded by three to the number of differences, with no power of the volume. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01
variable [NeZero n] {x y : Site n} {U : Config n} {a : ℝ}

theorem hop_difference (U : Config n) (μ : Fin 4) (i : Slot n) :
    ∑ j, ‖wilsonDiff U μ i j‖ ≤ 3 := by
  have f := hop_forward U μ i
  have b := hop_backward U μ i
  calc
    _ ≤ ∑ j, (1/2:ℝ)*(‖shift U μ i j‖ + ‖star (shift U μ) i j‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [wilsonDiff,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
        norm_mul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ 3 := by rw [← Finset.mul_sum,Finset.sum_add_distrib]; linarith

omit [NeZero n] in
theorem row_product (A B : Op n) (i : Slot n) {H : ℝ} (h : ∀ j, ∑ k, ‖B j k‖ ≤ H) :
    (∑ k, ‖(A*B) i k‖) ≤ (∑ j, ‖A i j‖) * H := by
  simp only [Matrix.mul_apply]
  apply (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [norm_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

theorem spin_bound (U : Config n) (ds : List (Fin 4)) (i : Slot n) :
    ∑ j, ‖spinDiffs U ds i j‖ ≤ (3:ℝ)^ds.length := by
  induction ds generalizing i with
  | nil => simp [spinDiffs,Matrix.one_apply,apply_ite norm]
  | cons μ ds ih =>
    apply (row_product (wilsonDiff U μ) (spinDiffs U ds) i ih).trans
    rw [List.length_cons,pow_succ,mul_comm ((3:ℝ)^_)]
    exact mul_le_mul_of_nonneg_right (hop_difference _ _ _) (by positivity)

#print axioms BoundaryWords.hop_difference
#print axioms BoundaryWords.row_product
#print axioms BoundaryWords.spin_bound

end BoundaryWords
end
