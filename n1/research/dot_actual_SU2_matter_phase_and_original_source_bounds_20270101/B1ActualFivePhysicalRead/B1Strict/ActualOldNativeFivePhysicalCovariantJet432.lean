import ActualOldNativeFivePhysicalMarkedJet432
import Step05ActualRawTopPhysicalCovFaceFirst432
/-! Actual transported compact chart clover first coefficient:
outer transport derivatives vanish because the true curvature
constant is zero. Every ordered path is the literal physical
positive/negative route, not an untransported stencil assumption. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable {n:ℕ}[NeZero n]
def fivePhysicalTransportedCloverCoeff432(A:RawTopPhysicalPotential432 n)(y:Site n)(p:List Step)(μ ν:Fin 4)(a:Fin 3):ℝ:=
  (1/4:ℝ)*(rawTopPhysicalCovFaceCoeff432 A y p μ ν 1 a+
    rawTopPhysicalCovFaceCoeff432 A y (p++[.inr μ]) μ ν 1 a+
    rawTopPhysicalCovFaceCoeff432 A y (p++[.inr ν]) μ ν 1 a+
    rawTopPhysicalCovFaceCoeff432 A y (p++[.inr μ,.inr ν]) μ ν 1 a)
theorem fivePhysicalTransportedCloverCoeffEq432(A:RawTopPhysicalPotential432 n)(y:Site n)(p:List Step)(μ ν:Fin 4)(a:Fin 3):
    fivePhysicalTransportedCloverCoeff432 A y p μ ν a=
      fivePhysicalCoeffClover432 A (endSigned y p) μ ν a:=by
  unfold fivePhysicalTransportedCloverCoeff432 fivePhysicalCoeffClover432
  simp_rw [rawTopPhysicalCovFaceCoeffOne432,rawTopPhysicalFaceCoeffOne432,endSigned_append]
  rfl
theorem fivePhysicalTransportedCenteredJet432(x:Site n)(P:ℕ)(hn:2*(P+1+3)<n)
    (B:Fin 3→FiveConstantCurv432)(T:Fin 3→FiveAffineCurv432)
    (hB:∀a i j,B a i j= -B a j i)(hT:∀a s i j,T a s i j= -T a s j i)
    (hclosed:∀a i j k,T a i j k+T a j k i+T a k i j=0)
    (z:LiftVector)(hz:fiveLiftBound432 P z)(μ ν k:Fin 4)(a:Fin 3):
    (fivePhysicalTransportedCloverCoeff432 (fivePhysicalColorAffine432 x (P+1+3) B T)
      (fiveLiftSite432 x z) [.inl k] μ ν a-
      fivePhysicalTransportedCloverCoeff432 (fivePhysicalColorAffine432 x (P+1+3) B T)
      (fiveLiftSite432 x z) [.inr k] μ ν a)/2=T a k μ ν:=by
  rw [fivePhysicalTransportedCloverCoeffEq432,fivePhysicalTransportedCloverCoeffEq432]
  exact fivePhysicalCoeffCenteredJet432 x P hn B T hB hT hclosed z hz μ ν k a
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.fivePhysicalTransportedCloverCoeffEq432
#print axioms Step17Source.Occupied.Marked.fivePhysicalTransportedCenteredJet432
