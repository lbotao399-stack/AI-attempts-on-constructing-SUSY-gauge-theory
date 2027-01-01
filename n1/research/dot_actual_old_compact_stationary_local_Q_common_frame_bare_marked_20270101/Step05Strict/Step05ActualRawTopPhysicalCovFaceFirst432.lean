import Step05ActualRawTopPhysicalCurvatureFirstBianchi432
import Step05ActualRawTopPhysicalCurvatureZero432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem rawTopPhysicalFaceLieRead432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(i j:Fin 4)(k:ℕ)(a:Fin 3):
    colorCoeff (rawTopPhysicalFaceLieCoeff432 A x i j k) a=
      rawTopPhysicalFaceCoeff432 A x i j k a:=by
  rw [rawTopPhysicalFaceLieCoeff432,colorCoeff_sum]
  simp_rw [colorCoeff_smul,colorCoeff_basis]
  simp [eq_comm]

/-- Exact first coefficient of actual transported physical leaf.
Both outer path derivatives multiply the zero actual curvature
constant, so only the genuine endpoint face derivative survives.
All winding labels and path multiplicity are preserved. -/
theorem rawTopPhysicalCovFaceCoeffOne432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3):
    rawTopPhysicalCovFaceCoeff432 A x p i j 1 a=
      curl (fun e=>A e a) (endSigned x p) i j:=by
  unfold rawTopPhysicalCovFaceCoeff432
  simp [Finset.sum_range_succ,rawTopPhysicalPathCoeffZero432,
    rawTopPhysicalFaceLieCoeffZero432,rawTopPhysicalFaceLieRead432,
    rawTopPhysicalFaceCoeffOne432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalCovFaceCoeffOne432
