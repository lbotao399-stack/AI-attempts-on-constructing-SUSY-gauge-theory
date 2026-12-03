import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel

/-! The simultaneous row and column residual identity for an invertible
linear operator. In the Wilson application the two linear functionals are
inner products against the local basis vector and cut-off adjoint column.
The last theorem uses a bound on the inverse and a dual residual bound.
Neither bound presupposes that the interacting coefficient is close to its
infinite-lattice value. -/

namespace ReferenceParametrix

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem two_residual_identity (D : E ≃ₗ[𝕜] E) (readout row : E →ₗ[𝕜] 𝕜)
    (source col : E) :
    readout (D.symm source) - readout col =
      row (source - D col) +
        (readout - row.comp D.toLinearMap) (D.symm (source - D col)) := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    D.apply_symm_apply, map_sub, D.symm_apply_apply]
  abel

theorem two_residual_bound (D : E ≃ₗ[𝕜] E) (readout row : E →ₗ[𝕜] 𝕜)
    (source col : E) (localError rowError inverseBound colError : ℝ)
    (hs : 0 ≤ rowError) (hInv : 0 ≤ inverseBound)
    (hLocal : ‖row (source - D col)‖ ≤ localError)
    (hRow : ∀ z, ‖(readout - row.comp D.toLinearMap) z‖ ≤ rowError * ‖z‖)
    (hInverse : ∀ z, ‖D.symm z‖ ≤ inverseBound * ‖z‖)
    (hCol : ‖source - D col‖ ≤ colError) :
    ‖readout (D.symm source) - readout col‖ ≤
      localError + rowError * (inverseBound * colError) := by
  rw [two_residual_identity]
  apply (norm_add_le _ _).trans
  apply add_le_add hLocal
  apply (hRow _).trans
  apply mul_le_mul_of_nonneg_left _ hs
  exact (hInverse _).trans (mul_le_mul_of_nonneg_left hCol hInv)

#print axioms two_residual_identity
#print axioms two_residual_bound

end ReferenceParametrix
