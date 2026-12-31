import ActualPrePointSpectralMoments432
import ActualPrePointLowerCone432
import ActualPrePointStrictKernel432

/-! Transport actual old lower-family residual heat/momentum
operators to the same high selected carrier by the physical
common-word isometry. Conjugation is bounded linear in the row,
so the operator-norm smoothness survives exactly. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open GoT GoT.Theory
open scoped Topology ContDiff
noncomputable section
variable {H1 H2 : Type}
  [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
  [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]

/-- Operator conjugation between the OLD and HIGH completed
word spaces, not multiplication by unconstrained matrix. -/
def actualConjugateRow (J : H1≃ₗᵢ[ℂ] H2) :
    BoundedRow H1→L[ℂ] BoundedRow H2 := by
  let j := J.toContinuousLinearEquiv.toContinuousLinearMap
  let k := J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A : BoundedRow H1→ₗ[ℂ] BoundedRow H2 :=
    { toFun := fun T=>j.comp (T.comp k)
      map_add' T S := by ext x; simp [j,k]
      map_smul' c T := by ext x; simp [j,k] }
  refine A.mkContinuous 1 ?_
  intro T
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖J (T (J.symm x))‖≤_
  rw [J.norm_map,←J.symm.norm_map x]
  exact T.le_opNorm (J.symm x)

theorem actualConjugateRow_apply (J : H1≃ₗᵢ[ℂ] H2)
    (T : BoundedRow H1) (x : H2) :
    actualConjugateRow J T x=J (T (J.symm x)) := rfl

/-- Exact transported smooth residual row of the fixed old
physical cone. The time gap epsilon stays positive; the
spacetime translation coordinates are in the old frame and
will be mapped to the target by the fixed coordinate isometry. -/
theorem actualConjugateResidualSmooth
    (J : H1≃ₗᵢ[ℂ] H2)
    (U : PoincareRep H1) (sp : U.SpectrumIn forwardCone)
    {κ : ℝ→Test} (hκ : Recon.IsHeat κ) (l : List (Fin 4)) :
    ContDiffOn ℝ ∞ (fun z=>actualConjugateRow J
      (Spectral.actualResidualOperator U κ l z)) {z : ℝ×E4 | 0<z.1} := by
  exact ((actualConjugateRow J).restrictScalars ℝ).contDiff.comp_contDiffOn
    (Spectral.actualResidualOperatorSmooth U sp hκ l)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualConjugateResidualSmooth
