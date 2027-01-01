import ActualOldNativePathJetOneLinear432
import ActualOldDQOutputColorGaugeRebound432
/-! Original actual native DF all-color covariance under arbitrary
local physical gauge, retaining signed stored-read predecessor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
variable {n:ℕ}[NeZero n]
theorem actualOldNativeCurvatureGaugeAllColors432(g:Site n→SU2)(U:Config n)(x:Site n)
    (μ ν:Fin 4)(e:Link n)(c d:Fin 3):
    (∑ k:Fin 3,adjColor (g e.1) k c*
      actualNativeCurvatureJet (actualOldJetGaugeField432 g U) x μ ν e k d)=
    ∑ k:Fin 3,adjColor (g x) d k*actualNativeCurvatureJet U x μ ν e c k:=by
  let p:=nativeSelectedFaceRoute μ ν
  let U':=actualOldJetGaugeField432 g U
  have h:=actualOldPathJetGaugeOne432 g U (oneStoredColor e c) x p
  have hEnd:endSigned x p=x:=actualOldCurvatureRouteClosed432 x μ ν
  rw [hEnd,actualOldNativeOneStoredGaugeExpansion432] at h
  change actualOldNativePathJetOneLinear432 U' x p
      (∑ k:Fin 3,(adjColor (g e.1) k c:ℂ)•oneStoredColor e k)=_ at h
  rw [map_sum] at h
  simp_rw [map_smul] at h
  have hc:=congrArg (fun A:Mat2=>colorCoeff A d) h
  rw [colorCoeff_sum,actualOldColorCoeffConjugate432] at hc
  simp_rw [colorCoeff_smul] at hc
  exact hc
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurvatureGaugeAllColors432
