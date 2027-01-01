import ActualOldNativeFiveAffinePhysicalFaces432
import Step05ActualRawTopPhysicalCurvatureFirstBianchi432
/-! Exact actual physical raw curvature coefficient one on the
literal Five color affine test. The native source is the original
real compact chart exp and signed stored positive face route,
not a substitute curvature operator. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable {n:ℕ}[NeZero n]
def fivePhysicalColorAffine432(x:Site n)(P:ℕ)
    (B:Fin 3→FiveConstantCurv432)(T:Fin 3→FiveAffineCurv432):RawTopPhysicalPotential432 n:=
    fun e c=>fiveLiftPhysicalPotential432 x P (B c) (T c) e
theorem fivePhysicalColorFaceCoeffOne432(x:Site n)(P:ℕ)(hn:2*P<n)
    (B:Fin 3→FiveConstantCurv432)(T:Fin 3→FiveAffineCurv432)
    (z:LiftVector)(μ ν:Fin 4)(a:Fin 3)
    (hz:fiveLiftBound432 P z)
    (hμ:fiveLiftBound432 P (z+fiveLiftIntegerStep432 μ))
    (hν:fiveLiftBound432 P (z+fiveLiftIntegerStep432 ν)):
    rawTopPhysicalFaceCoeff432 (fivePhysicalColorAffine432 x P B T) (fiveLiftSite432 x z) μ ν 1 a=
      actualFiveAffineRadialFace432 (B a) (T a) (fiveLiftReal432 z) μ ν:=by
  rw [rawTopPhysicalFaceCoeffOne432]
  exact fiveLiftPhysicalFace432 x P hn (B a) (T a) z μ ν hz hμ hν
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.fivePhysicalColorFaceCoeffOne432
