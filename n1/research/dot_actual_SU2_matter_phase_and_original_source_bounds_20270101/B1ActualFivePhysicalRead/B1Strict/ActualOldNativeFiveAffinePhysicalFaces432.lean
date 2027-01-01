import ActualOldNativeFiveAffinePhysicalLift432
import OriginalActualNativeAdditiveAxialCurl851
/-! Actual positive-stored physical curl for the literal Five affine
jet field on the injective finite native box. The test does not use
periodic copies as distinct, or assume a global affine torus field. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable {n:ℕ}[NeZero n]
theorem fiveLiftRealAdvance432(z:LiftVector)(j:Fin 4):
    fiveLiftReal432 (z+fiveLiftIntegerStep432 j)=fiveLiftReal432 z+actualFiveLiftStep432 j:=by
  funext k
  by_cases h:k=j <;> simp [fiveLiftReal432,fiveLiftIntegerStep432,actualFiveLiftStep432,Pi.add_apply,h,Int.cast_add]
theorem fiveLiftPhysicalFace432(x:Site n)(P:ℕ)(hn:2*P<n)
    (B:FiveConstantCurv432)(T:FiveAffineCurv432)(z:LiftVector)(μ ν:Fin 4)
    (hz:fiveLiftBound432 P z)
    (hμ:fiveLiftBound432 P (z+fiveLiftIntegerStep432 μ))
    (hν:fiveLiftBound432 P (z+fiveLiftIntegerStep432 ν)):
    curl (fiveLiftPhysicalPotential432 x P B T) (fiveLiftSite432 x z) μ ν=
      actualFiveAffineRadialFace432 B T (fiveLiftReal432 z) μ ν:=by
  unfold curl actualFiveAffineRadialFace432
  rw [←fiveLiftSiteAdvance432 x z μ,←fiveLiftSiteAdvance432 x z ν]
  rw [fiveLiftPhysicalPotentialRead432 x P hn B T z hz μ,
    fiveLiftPhysicalPotentialRead432 x P hn B T z hz ν,
    fiveLiftPhysicalPotentialRead432 x P hn B T _ hμ ν,
    fiveLiftPhysicalPotentialRead432 x P hn B T _ hν μ,
    fiveLiftRealAdvance432,fiveLiftRealAdvance432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.fiveLiftPhysicalFace432
