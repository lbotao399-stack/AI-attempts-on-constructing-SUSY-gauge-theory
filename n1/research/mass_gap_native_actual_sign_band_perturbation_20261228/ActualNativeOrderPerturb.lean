import XuGap.ActualNativePathPerturb
import XuGap.ActualNativePhysicalSignPath
namespace XuGap.ActualNativeOrderPerturb
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators
open XuGap.ActualNativePathPerturb XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeFinitePath XuGap.ActualNativeOrderAverage XuGap.ActualNativeOrderedTransport
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeSpinColorLift XuGap.ActualNativeQColor
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport XuGap.ActualNativeBandSignHaar
variable {A:Type*} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℂ A]
theorem orderTransport_perturb (n:ℕ) (U V:Site n→Step→A)
    (hU:∀ x a,‖U x a‖ ≤ 1) (hV:∀ x a,‖V x a‖ ≤ 1)
    (ε:ℝ) (hε:0 ≤ ε) (hUV:∀ x a,‖U x a-V x a‖ ≤ ε)
    (x:Site n) (r:Index):
    ‖orderTransport n U x r-orderTransport n V x r‖ ≤ indexLength r*ε:=by
  unfold orderTransport
  rw [←avgOrders_sub]
  have hlen:0 ≤ indexLength r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  apply avgOrders_norm _ _ (mul_nonneg hlen hε)
  intro σ
  have h:=gridPath_perturb n U V hU hV ε hε hUV x (orderWord r σ)
  rwa [orderWord_length] at h

theorem physicalOrderTransport_perturb (n:ℕ) (U V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)‖ ≤ 1)
    (hV:∀ x a,‖(colorLift (V x a):ActualNativeQColor.COp)‖ ≤ 1)
    (ε:ℝ) (hε:0 ≤ ε)
    (hUV:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)-colorLift (V x a)‖ ≤ ε)
    (x:ActualNativeTorusWeight.Site n) (r:HIndex):
    ‖physicalOrderTransport n U x r-physicalOrderTransport n V x r‖ ≤ indexLength r*ε:=
  orderTransport_perturb (A:=ActualNativeQColor.COp) n (fun x a=>colorLift (U x a)) (fun x a=>colorLift (V x a)) hU hV ε hε hUV x r

end
end XuGap.ActualNativeOrderPerturb
#print axioms XuGap.ActualNativeOrderPerturb.orderTransport_perturb
#print axioms XuGap.ActualNativeOrderPerturb.physicalOrderTransport_perturb
