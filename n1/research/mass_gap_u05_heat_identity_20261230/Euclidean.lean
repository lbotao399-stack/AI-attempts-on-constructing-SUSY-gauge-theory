import ThermalWords.UnitaryControl

/-! Conjugation and transpose bounds on the operator norm, with no factor depending on the number of coordinates. -/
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

theorem euclidean_bound (A : Matrix I I ℂ) (x : EuclideanSpace ℂ I) :
    ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ :=
  A.l2_opNorm_mulVec x

theorem op_bound {A : Matrix I I ℂ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x : EuclideanSpace ℂ I, ‖Matrix.toEuclideanLin A x‖ ≤ B * ‖x‖) :
    ‖A‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hb h

theorem transpose_bound (A : Matrix I I ℂ) : ‖Aᵀ‖ ≤ ‖A‖ := by
  apply op_bound (norm_nonneg _)
  intro x
  let y : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm (fun i => conj (x i))
  have e : ‖y‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp [y]
  have t : ‖Matrix.toEuclideanLin Aᵀ x‖ = ‖Matrix.toEuclideanLin Aᴴ y‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have q : Matrix.toEuclideanLin Aᴴ y i = conj (Matrix.toEuclideanLin Aᵀ x i) := by
      simp [Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct,y]
    rw [q,RCLike.norm_conj]
  rw [t,← e]
  simpa only [Matrix.l2_opNorm_conjTranspose] using euclidean_bound Aᴴ y

#print axioms ThermalWords.euclidean_bound
#print axioms ThermalWords.op_bound
#print axioms ThermalWords.transpose_bound

end ThermalWords
end
