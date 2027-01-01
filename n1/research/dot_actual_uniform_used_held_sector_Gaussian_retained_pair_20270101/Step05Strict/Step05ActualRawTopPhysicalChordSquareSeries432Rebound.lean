import Step05ActualRawTopPhysicalFaceLieSeries432Rebound

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def rawTopScalarPartLinear432:Mat2→ₗ[ℝ]ℝ where
  toFun M:=(M 0 0).re
  map_add' _ _:=rfl
  map_smul' r M:=by
    change ((r:ℂ)*M 0 0).re=r*(M 0 0).re
    simp [Complex.mul_re]

def rawTopScalarPartCLM432:Mat2→L[ℝ]ℝ:=
  rawTopScalarPartLinear432.toContinuousLinearMap

/-- Exact RAW positive physical Wilson chord squared, in
ordinary real variable coefficients, not curvature squared
without its native quartic residual. -/
def rawTopPhysicalChordSquareCoeff432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(i j:Fin 4)(k:ℕ):ℝ:=
  2*(if k=0 then 1 else 0)-2*rawTopScalarPartCLM432
    (rawTopPhysicalPathCoeff432 A x (rawTopPhysicalFaceRoute432 i j) k)

theorem rawTopPhysicalChordSquareHasSum432(A:RawTopPhysicalPotential432 n)
    (w:ℝ)(x:Site n)(i j:Fin 4):
    HasSum (fun k=>w^k*rawTopPhysicalChordSquareCoeff432 A x i j k)
      (chord (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A w) x i j)^2):=by
  have h:=rawTopPhysicalRealPathHasSum432 A w x (rawTopPhysicalFaceRoute432 i j)
  rw [rawTopPhysicalFacePathGroup432] at h
  have hs:=rawTopScalarPartCLM432.hasSum h
  have hs' : HasSum (fun k=>2*(w^k*rawTopScalarPartCLM432
    (rawTopPhysicalPathCoeff432 A x (rawTopPhysicalFaceRoute432 i j) k)))
    (2*rawTopScalarPartCLM432
      (fundamental (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A w) x i j))) :=by
    apply HasSum.mul_left
    simpa [←Complex.ofReal_pow,rawTopScalarPartCLM432] using hs
  have hz:HasSum (fun k:ℕ=>if k=0 then (2:ℝ) else 0) 2:=
    hasSum_ite_eq 0 2
  have hh:=hz.sub hs'
  have he : (fun k=>w^k*rawTopPhysicalChordSquareCoeff432 A x i j k)=
      (fun k=> (if k=0 then (2:ℝ) else 0)-2*(w^k*rawTopScalarPartCLM432
       (rawTopPhysicalPathCoeff432 A x (rawTopPhysicalFaceRoute432 i j) k))) := by
    funext k
    unfold rawTopPhysicalChordSquareCoeff432
    by_cases h:k=0
    · subst k;simp
    · simp [h];ring
  rw [he,chord_sq]
  exact hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalChordSquareHasSum432
