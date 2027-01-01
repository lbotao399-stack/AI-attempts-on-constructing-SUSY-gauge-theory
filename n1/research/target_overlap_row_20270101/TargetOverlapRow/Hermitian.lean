import TargetOverlapRow.Shift

/-! Only one direction contributes, including at an antiperiodic seam. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

theorem gamma_unit (cut : Paper.Lattice N) (V : GaugeField N) (i : Fin 4) :
    ‖(onSpin (gamma i) : FieldOp N)‖ = 1 := by
  have h := (frame (N := N) adjointHom V cut).gamma_norm i
  change ‖spin N (Fin 3) (gammaOp i)‖ = 1 at h
  rw [spin_is] at h
  exact h

theorem half (X : FieldOp N) :
    ‖(1/2:ℝ) • (X + star X)‖ ≤ ‖X‖ ∧ ‖(1/2:ℝ) • (X - star X)‖ ≤ ‖X‖ := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have a := norm_add_le X (star X)
  have b := norm_sub_le X (star X)
  rw [norm_star] at a b
  constructor <;> linarith

theorem hermitian_bound (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) :
    ‖hermitianSlope cut V e a‖ ≤ 4 := by
  rw [hermitianSlope, Finset.sum_eq_single e.2]
  · refine (norm_mul_le _ _).trans ?_
    rw [chir cut V, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    refine (add_le_add le_rfl (norm_mul_le _ _)).trans ?_
    rw [gamma_unit cut V, one_mul]
    have b := half (hoppingSlope cut V e a e.2)
    linarith [b.1, b.2, hop_bound cut V e a e.2]
  · intro i _ hi
    simp [shift_miss cut V e a i hi]
  · simp

end
end TargetOverlapRow

#print axioms TargetOverlapRow.gamma_unit
#print axioms TargetOverlapRow.half
#print axioms TargetOverlapRow.hermitian_bound
