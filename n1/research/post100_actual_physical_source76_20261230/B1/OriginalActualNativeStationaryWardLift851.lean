import OriginalActualNativeStationaryWard851
import OriginalActualNativeStationaryCurvatureLift851

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativeStationaryWardLift851
open ActualFiniteSU2OverlapU01 ActualNativeStationaryWard851
  ActualNativeStationaryCurvatureLift851 ActualNativeAxialWitnessGenerator851
  ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open scoped BigOperators
noncomputable section
variable {n:ℕ} [NeZero n]

/-- The actual generated native colored axial potential and curvature
row. A wrapping link uses its literal full-period windingVal. -/
def coloredPotential (a:ColorInput n) (base:Site n) : ColorSite n :=
  fun x=>axialPotential (fun e=>a (e,x.2)) base x.1

def coloredLift (a:ColorInput n) (base:Site n) : ColorInput n :=
  fun e=>curvatureLift (fun l=>a (l,e.2)) base e.1

/-- Exact physical gauge/cochain identity in ALL original real Lie
coordinates, including actual full winding slots. -/
theorem coloredLift_eq (a:ColorInput n) (base:Site n) (hn:1<n) :
    a-gradColor (coloredPotential a base)=coloredLift a base := by
  funext e
  exact axialResidualLift (fun l=>a (l,e.2)) base hn e.1

variable {V:Type*} [AddCommGroup V] [Module ℝ V]
omit [NeZero n] in
theorem linearVal_sub (c:ColorSlot n→V) (a b:ColorInput n) :
    linearVal c (a-b)=linearVal c a-linearVal c b := by
  simp only [linearVal,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
omit [NeZero n] in
theorem bilinearVal_sub_left (c:ColorSlot n→ColorSlot n→V) (a b d:ColorInput n) :
    bilinearVal c (a-b) d=bilinearVal c a d-bilinearVal c b d := by
  simp only [bilinearVal,Pi.sub_apply,sub_mul,sub_smul,Finset.sum_sub_distrib]
omit [NeZero n] in
theorem bilinearVal_sub_right (c:ColorSlot n→ColorSlot n→V) (a b d:ColorInput n) :
    bilinearVal c d (a-b)=bilinearVal c d a-bilinearVal c d b := by
  simp only [bilinearVal,Pi.sub_apply,mul_sub,sub_smul,Finset.sum_sub_distrib]

/-- Original leading degree-one stationary covariance coefficient
with matched flat residual produces the literal generated full-color
curvature/winding row. There is NO separate Ward or lift hypothesis. -/
theorem actualStationaryFirstLift (c:ColorSlot n→V)
    (R0:V) (T1:ColorSite n→V→ₗ[ℝ] V) (hzero:R0=0)
    (hCov:∀ a phi,linearVal c (a+gradColor phi)=linearVal c a+T1 phi R0)
    (a:ColorInput n) (base:Site n) (hn:1<n) :
    linearVal c a=linearVal c (coloredLift a base) := by
  have hw:=firstWard_from_covariance c R0 T1 hzero hCov
  rw [← coloredLift_eq a base hn,linearVal_sub,hw,sub_zero]

/-- Original matched degree-two stationary covariance coefficient,
retaining the exact nonlinear gauge chart correction. After matching
both lower degrees, actual separately polarized Ward follows and the
generated literal two physical argument curvature/winding lifts agree
with the original Taylor row. No arbitrary quotient or toron zero. -/
theorem actualStationarySecondLift
    (c1:ColorSlot n→V) (c2:ColorSlot n→ColorSlot n→V)
    (hSym:∀ e f,c2 e f=c2 f e)
    (R0:V) (T1 T2:ColorSite n→V→ₗ[ℝ] V)
    (hzero:R0=0) (hlower:∀ a,linearVal c1 a=0)
    (hCov:∀ a phi,
      linearVal c1 (gaugeQuadColor a phi)+bilinearVal c2 (a+gradColor phi) (a+gradColor phi)=
      bilinearVal c2 a a+T1 phi (linearVal c1 a)+T2 phi R0)
    (a b:ColorInput n) (base:Site n) (hn:1<n) :
    bilinearVal c2 a b=bilinearVal c2 (coloredLift a base) (coloredLift b base) := by
  obtain ⟨hr,hl⟩:=secondWard_from_matched_covariance c1 c2 hSym R0 T1 T2 hzero hlower hCov
  rw [← coloredLift_eq a base hn,← coloredLift_eq b base hn,
    bilinearVal_sub_left,hl,sub_zero,bilinearVal_sub_right,hr,sub_zero]

end
end XuGap.ActualNativeStationaryWardLift851
#print axioms XuGap.ActualNativeStationaryWardLift851.coloredLift_eq
#print axioms XuGap.ActualNativeStationaryWardLift851.actualStationaryFirstLift
#print axioms XuGap.ActualNativeStationaryWardLift851.actualStationarySecondLift
