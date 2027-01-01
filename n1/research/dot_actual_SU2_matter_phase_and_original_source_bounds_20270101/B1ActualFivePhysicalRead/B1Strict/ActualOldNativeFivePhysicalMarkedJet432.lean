import ActualOldNativeFivePhysicalFirstJet432
import ActualOldNativeFiveAffinePhysicalClover432
/-! Actual first-order physical compact chart color curvature
clover and centered difference on the same literal affine test
field. This is one physical local test source, not the full marked
Taylor product, loop source or interacting five contraction. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable {n:ℕ}[NeZero n]
def fivePhysicalCoeffClover432(A:RawTopPhysicalPotential432 n)(y:Site n)(μ ν:Fin 4)(a:Fin 3):ℝ:=
    (1/4:ℝ)*(rawTopPhysicalFaceCoeff432 A y μ ν 1 a+
      rawTopPhysicalFaceCoeff432 A (retreat y μ) μ ν 1 a+
      rawTopPhysicalFaceCoeff432 A (retreat y ν) μ ν 1 a+
      rawTopPhysicalFaceCoeff432 A (retreat (retreat y μ) ν) μ ν 1 a)
theorem fivePhysicalCoeffCloverEq432(x:Site n)(P:ℕ)(hn:2*(P+3)<n)
    (B:Fin 3→FiveConstantCurv432)(T:Fin 3→FiveAffineCurv432)
    (hB:∀a i j,B a i j= -B a j i)(hT:∀a s i j,T a s i j= -T a s j i)
    (hclosed:∀a i j k,T a i j k+T a j k i+T a k i j=0)
    (z:LiftVector)(hz:fiveLiftBound432 P z)(μ ν:Fin 4)(a:Fin 3):
    fivePhysicalCoeffClover432 (fivePhysicalColorAffine432 x (P+3) B T)
      (fiveLiftSite432 x z) μ ν a=
      B a μ ν+∑σ,fiveLiftReal432 z σ*T a σ μ ν:=by
  unfold fivePhysicalCoeffClover432
  simp_rw [rawTopPhysicalFaceCoeffOne432]
  exact fivePhysicalCloverEq432 x P hn (B a) (T a) (hB a) (hT a) (hclosed a) z hz μ ν
theorem fivePhysicalCoeffCenteredJet432(x:Site n)(P:ℕ)(hn:2*(P+1+3)<n)
    (B:Fin 3→FiveConstantCurv432)(T:Fin 3→FiveAffineCurv432)
    (hB:∀a i j,B a i j= -B a j i)(hT:∀a s i j,T a s i j= -T a s j i)
    (hclosed:∀a i j k,T a i j k+T a j k i+T a k i j=0)
    (z:LiftVector)(hz:fiveLiftBound432 P z)(μ ν k:Fin 4)(a:Fin 3):
    (fivePhysicalCoeffClover432 (fivePhysicalColorAffine432 x (P+1+3) B T)
      (advance (fiveLiftSite432 x z) k) μ ν a-
      fivePhysicalCoeffClover432 (fivePhysicalColorAffine432 x (P+1+3) B T)
      (retreat (fiveLiftSite432 x z) k) μ ν a)/2=T a k μ ν:=by
  rw [←fiveLiftSiteAdvance432,←fiveLiftSiteRetreat432]
  rw [fivePhysicalCoeffCloverEq432 x (P+1) hn B T hB hT hclosed _ (fiveLiftBoundAdvance432 P z k hz),
      fivePhysicalCoeffCloverEq432 x (P+1) hn B T hB hT hclosed _ (fiveLiftBoundRetreat432 P z k hz)]
  rw [fiveLiftRealAdvance432,fiveLiftRealRetreat432]
  have h:=actualFiveAffineRadialCloverDifference432 (B a) (T a) (hB a) (hT a) (hclosed a)
    (fiveLiftReal432 z) μ ν k
  simp_rw [actualFiveAffineRadialCloverEq432 (B a) (T a) (hB a) (hT a) (hclosed a)] at h
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.fivePhysicalCoeffCloverEq432
#print axioms Step17Source.Occupied.Marked.fivePhysicalCoeffCenteredJet432
