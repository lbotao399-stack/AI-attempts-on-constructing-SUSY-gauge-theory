import YM.CF.BPress.Lute.Sums
import YM.CF.BPress.Magnets
/-! The reference pairing for the adjoint. It is constant and fixed by the center, so the path
between a center translate and itself has zero winding. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.BPress.Lute
open Function Finset Filter NormedSpace InnerProductSpace SU SU.Pair Spin Spin.Paint Lattice Fock Complex
open scoped Topology Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators Kronecker InnerProductSpace ContDiff
attribute [local instance] opCStarAlgebra
namespace Music
def basis : Op Slot := (1 : Op (Fin 1)) ⊗ₖ pairing
lemma basis_acts : Spin.Sym basis := by
 unfold basis; constructor
 · rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, pairing_trans]
 · exact Matrix.kronecker_mem_unitary (unitary _).one_mem pairing_mem
 rw [Matrix.det_kronecker, Matrix.det_one, pairing_det]; simp
lemma basis_flip : IsSelfAdjoint basis := by
 unfold basis; apply (show star _ = _ from ?_); rw [op_star_kron, star_one, pairing_star]
abbrev wave (z : Fin 2) : Op Slot := Paint.swivelC (Mag.center z)⁻¹ basis
lemma wave_s (i : Fin 2) : Spin.Sym (wave i) := turn_plan basis_acts _
/-- The center acts trivially on the adjoint. -/
lemma matter_center (z : Fin 2) : matter (Mag.center z) = 1 := by
 rcases eq_or_ne z 0 with rfl | h
 · rw [Mag.center_zero, map_one]
 obtain rfl : z = 1 := by omega
 change matter (central ^ 1) = 1; rw [pow_one, central_matter]
lemma wave_eq (z : Fin 2) : wave z = basis := by
 change (matter (Mag.center z)⁻¹).val * basis * (matter (Mag.center z)⁻¹).valᵀ = basis
 rw [map_inv, matter_center, inv_one]; simp
lemma tune_price (i : Fin 2) : Swing (wave i * star basis) 0 := by
 rw [wave_eq, basis_acts.gate.2]; exact Swing.zeroS _
end Music
end YM.CF.BPress.Lute
