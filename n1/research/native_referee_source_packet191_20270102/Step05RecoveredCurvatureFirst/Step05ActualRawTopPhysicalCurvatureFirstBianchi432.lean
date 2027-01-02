import Step05ActualRawTopDirectPhysicalTaylor432
import OriginalActualNativeAdditiveAxialCurl851

/-! Source-only recovery of the missing original literal physical
first curvature donor. Its exact theorem signatures are read from
archived PhysicalQuadraticPath and CovFaceFirst clients. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem rawTopPhysicalPathCoeffOneCons432(A:RawTopPhysicalPotential432 n)(x:Site n)(t:Step)(p:List Step):
    rawTopPhysicalPathCoeff432 A x (t::p) 1=rawTopPhysicalSignedMatrix432 A x t+
      rawTopPhysicalPathCoeff432 A (stepEnd x t) p 1:=by
  simp [rawTopPhysicalPathCoeff432,rawTopPhysicalExpCoeff432,Finset.sum_range_succ,rawTopPhysicalPathCoeffZero432] <;> abel

private theorem rawTopPhysicalStoredColorReadRecovery432(A:RawTopPhysicalPotential432 n)(e:Link n)(a:Fin 3):
    colorCoeff (rawTopPhysicalStoredMatrix432 A e) a=A e a:=by
  rw [rawTopPhysicalStoredMatrix432,colorCoeff_sum]
  simp_rw [colorCoeff_smul,colorCoeff_basis]
  simp [eq_comm]
private theorem rawTopPhysicalNegColorReadRecovery432(B:Mat2)(a:Fin 3):colorCoeff (-B) a= -colorCoeff B a:=by
  simpa using colorCoeff_smul (-1:ℝ) B a

theorem rawTopPhysicalFaceCoeffOne432(A:RawTopPhysicalPotential432 n)(x:Site n)(i j:Fin 4)(a:Fin 3):
    rawTopPhysicalFaceCoeff432 A x i j 1 a=curl (fun e=>A e a) x i j:=by
  have h1:retreat (advance (advance x i) j) i=advance x j:=by
    rw [advance_comm,retreat_advance]
  have h2:retreat (advance x j) j=x:=retreat_advance _ _
  unfold rawTopPhysicalFaceCoeff432 rawTopPhysicalFaceRoute432 curl
  simp only [rawTopPhysicalPathCoeffOneCons432,rawTopPhysicalSignedMatrix432,stepEnd,h1,h2]
  simp only [rawTopPhysicalPathCoeff432,one_ne_zero,if_false,add_zero,colorCoeff_add,rawTopPhysicalNegColorReadRecovery432,
    rawTopPhysicalStoredColorReadRecovery432]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalPathCoeffOneCons432
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalFaceCoeffOne432
