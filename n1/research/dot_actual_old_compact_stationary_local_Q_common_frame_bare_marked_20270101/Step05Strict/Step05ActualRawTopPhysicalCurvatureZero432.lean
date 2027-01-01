import Step05ActualRawTopDirectPhysicalTaylor432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem rawTopPhysicalFaceCoeffZero432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(i j:Fin 4)(a:Fin 3):
    rawTopPhysicalFaceCoeff432 A x i j 0 a=0:=by
  unfold rawTopPhysicalFaceCoeff432
  rw [rawTopPhysicalPathCoeffZero432]
  simp [colorCoeff,traceReal,colorBasis_trace]

theorem rawTopPhysicalFaceLieCoeffZero432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(i j:Fin 4):
    rawTopPhysicalFaceLieCoeff432 A x i j 0=0:=by
  simp [rawTopPhysicalFaceLieCoeff432,rawTopPhysicalFaceCoeffZero432]

/-- The actual based leaf has no constant coefficient, including
all winding and repeated path reads: at zero the true path is
the identity and its actual endpoint face curvature is zero. -/
theorem rawTopPhysicalCovFaceCoeffZero432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3):
    rawTopPhysicalCovFaceCoeff432 A x p i j 0 a=0:=by
  simp [rawTopPhysicalCovFaceCoeff432,rawTopPhysicalFaceLieCoeffZero432,colorCoeff,traceReal]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalFaceCoeffZero432
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalCovFaceCoeffZero432
