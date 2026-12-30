import TargetReconstruction.Statements.Charges
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace TargetReconstruction.Charge
open MeasureTheory Filter Complex Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate FourierTransform
noncomputable section

/-- A relative norm bound gives a continuous factor on the ambient Hilbert space. -/
theorem factor {D H F : Type} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (A : D →ₗ[ℂ] F) (B : D →ₗ[ℂ] H)
    (hb : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C * ‖B x‖) :
    ∃ L : H →L[ℂ] F, ∀ x, L (B x) = A x := by
  let K := (LinearMap.range B).topologicalClosure
  let e := B.codRestrict K fun x => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self B x)
  have hd : DenseRange e := by
    intro y
    rw [closure_subtype, ← Set.range_comp]
    exact y.property
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨(A.extendOfNorm e).comp K.orthogonalProjectionOnto, fun x => ?_⟩
  change A.extendOfNorm e (K.orthogonalProjectionOnto (e x)) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact LinearMap.extendOfNorm_eq hd hb _

end
end TargetReconstruction.Charge
