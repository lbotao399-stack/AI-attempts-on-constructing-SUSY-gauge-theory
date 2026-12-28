import XuGap.NativeActualWordTransportReflection947
import XuGap.NativeActualBackLinkSU947
import XuGap.NativeReflectedTransportedBand947
namespace XuGap.NativeActualWordTransportNorm947
noncomputable section
open XuGap.ActualNativeColorNorm XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedTransportedBand947
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeReflectedBandVector947
open XuGap.ActualMagneticSignedPaths
open XuGap.NativeActualWordTransportReflection947 XuGap.NativeDonorColorEntries947
open XuGap.NativeDonorColorBridge947 XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeActualBackLinkSU947 XuGap.NativeActualReflectedBackLink947
open XuGap.NativeReflectedPeriodizedEdge947

theorem donorEntries_norm (u:U) (hu:SU u):‖(colorLift (donorEntries u):NativeReflectedTransportedBand947.SC→L[ℂ]NativeReflectedTransportedBand947.SC)‖≤1:=by
  apply (colorLift_norm (donorEntries u)).trans
  rw [donorEntries_action]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [donorAd_isometry u hu,one_mul]

theorem actualWordEdge_norm (n:ℕ) (eps:ℝ) (base:Vec→U) (hb:∀ x,SU (base x))
    (x:Grid n) (a:Step):‖(colorLift (actualWordEdge n eps base x a):NativeReflectedTransportedBand947.SC→L[ℂ]NativeReflectedTransportedBand947.SC)‖≤1:=
  donorEntries_norm _ (actual_periodized_back_SU n eps base hb x a)

theorem actualWordEdge_real (n:ℕ) (eps:ℝ) (base:Vec→U) (hb:∀ x,SU (base x))
    (x:Grid n) (a:Step) (i j:Fin 3):star (actualWordEdge n eps base x a i j)=actualWordEdge n eps base x a i j:=
  donorEntries_real _ (actual_periodized_back_SU n eps base hb x a) i j

theorem actualWordOrder_norm (n:ℕ) (eps:ℝ) (base:Vec→U) (hb:∀ x,SU (base x))
    (x:Grid n) (r:Alias):‖(colorLift (matrixOrderTransport n (actualWordEdge n eps base) x r):NativeReflectedTransportedBand947.SC→L[ℂ]NativeReflectedTransportedBand947.SC)‖≤1:=by
  rw [←physicalOrderTransport_color]
  exact physicalOrderTransport_norm n _ (actualWordEdge_norm n eps base hb) x r

/-- Actual original real-word color finite transport and reflected
native comparison, including literal endpoint frame and all24 orders. -/
theorem actual_nativeTransported_reflection (n:ℕ) [NeZero n] (k:ℕ) (eps:ℝ)
    (base:Vec→U) (hb:∀ x,SU (base x)) (v:Grid n→NativeReflectedTransportedBand947.SC) (x:Grid n):
    nativeTransportedApply k (fun r y=>matrixOrderTransport n (actualWordEdgeR n eps base) y r)
      (reflectedField v) x=
    SColor (nativeTransportedApply k (fun r y=>matrixOrderTransport n (actualWordEdge n eps base) y r) v (rGrid x)):=by
  apply nativeTransported_reflection
  · intro r y
    exact actualWordOrder_reflect n eps base y r
  · intro r y
    exact actualWordOrder_norm n eps base hb y r

end
end XuGap.NativeActualWordTransportNorm947
#print axioms XuGap.NativeActualWordTransportNorm947.donorEntries_norm
#print axioms XuGap.NativeActualWordTransportNorm947.actualWordEdge_norm
#print axioms XuGap.NativeActualWordTransportNorm947.actualWordEdge_real
#print axioms XuGap.NativeActualWordTransportNorm947.actualWordOrder_norm
#print axioms XuGap.NativeActualWordTransportNorm947.actual_nativeTransported_reflection
