import ThermalWords.Euclidean
import ThermalWords.MixedPairs

/-! The ordered site map is an isometry, and taking the antisymmetric part is contractive. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem reorder_bound (A : Matrix J J ℂ) (e : I ≃ J) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  let B : Matrix I I ℂ := fun i j => A (e i) (e j)
  apply op_bound (norm_nonneg _)
  intro x
  let y : EuclideanSpace ℂ J := (EuclideanSpace.equiv J ℂ).symm (fun j => x (e.symm j))
  have p : ‖y‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    exact e.symm.sum_comp fun i => ‖x i‖^2
  have q (i : I) : Matrix.toEuclideanLin B x i = Matrix.toEuclideanLin A y (e i) := by
    simp only [Matrix.toEuclideanLin_apply]
    change ∑ j, A (e i) (e j) * x j = ∑ j, A (e i) j * x (e.symm j)
    rw [← e.sum_comp (fun j => A (e i) j * x (e.symm j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e.symm_apply_apply]
  have t : ‖Matrix.toEuclideanLin B x‖ = ‖Matrix.toEuclideanLin A y‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp_rw [q]
    exact congrArg Real.sqrt (e.sum_comp fun j => ‖Matrix.toEuclideanLin A y j‖^2)
  exact t.trans_le ((euclidean_bound A y).trans_eq (by rw [p]))

variable {N : ℕ}

theorem skew_bound (M : Kernel N) : ‖skewPart M‖ ≤ ‖M‖ := by
  rw [skewPart,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith [norm_sub_le M Mᵀ,transpose_bound M]

theorem skew_gap (M A : Kernel N) : ‖skewPart M - skewPart A‖ ≤ ‖M - A‖ := by
  have e : skewPart M - skewPart A = skewPart (M-A) := by
    rw [skewPart,skewPart,skewPart,Matrix.transpose_sub,← smul_sub,sub_sub_sub_comm]
  rw [e]
  exact skew_bound _

#print axioms ThermalWords.reorder_bound
#print axioms ThermalWords.skew_bound
#print axioms ThermalWords.skew_gap

end ThermalWords
end
