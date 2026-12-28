import XuGap.NativePhysicalWordChargedPath947
import XuGap.NativeActualWordTransportNorm947
namespace XuGap.NativeActualWordChargedApply947
noncomputable section
open scoped BigOperators
open XuGap.NativePhysicalWordCharged947 XuGap.NativePhysicalWordChargedPath947
open XuGap.NativePhysicalColorTensor947 XuGap.NativeActualWordTransportNorm947
open XuGap.NativeReflectedTransportedBand947 XuGap.NativeReflectedGrid947
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeReflectedBandVector947
open XuGap.NativeActualWordTransportReflection947 XuGap.NativeActualReflectedBackLink947
open XuGap.NativeReflectedPeriodizedEdge947 XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeOrderedTransport
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeBandKernel

def actualFundamentalEdge (n:ℕ) (eps:ℝ) (base:Vec→U) (x:Grid n)
    (a:ActualMagneticSignedPaths.Step):U:=periodizedBackLink n (backLift n eps base) x a

def chargedOrder (n:ℕ) (eps:ℝ) (base:Vec→U) (x:Grid n) (r:Alias):PhysSC→L[ℂ]PhysSC:=
  orderTransport n (Cedge (actualFundamentalEdge n eps base)) x r

def chargedNativeApply (n:ℕ) (k:ℕ) (eps:ℝ) (base:Vec→U)
    (v:Grid n→PhysSC) (x:Grid n):PhysSC:=
  ∑' r:Alias,liftedKernel k r (chargedOrder n eps base x r (v (x+reduce r)))

theorem actual_word_charged_order (n:ℕ) (eps:ℝ) (base:Vec→U) (x:Grid n) (r:Alias):
    B*colorLift (matrixOrderTransport n (actualWordEdge n eps base) x r)=chargedOrder n eps base x r*B:=by
  rw [←physicalOrderTransport_color]
  exact average_word_charged n (actualFundamentalEdge n eps base) x r

def wordNativeApply (n:ℕ) (k:ℕ) (eps:ℝ) (base:Vec→U)
    (v:Grid n→PhysSC) (x:Grid n):PhysSC:=
  nativeTransportedApply k (fun r y=>matrixOrderTransport n (actualWordEdge n eps base) y r) v x

/-- The same complete absolute native kernel after an exact color
change of basis. The actual order path conjugacy supplies hC below. -/
theorem word_charged_kernel_apply (n:ℕ) [NeZero n] (k:ℕ)
    (U:Alias→Grid n→Matrix (Fin 3) (Fin 3) ℂ)
    (C:Alias→Grid n→(PhysSC→L[ℂ]PhysSC))
    (hU:∀ r x,‖(colorLift (U r x):PhysSC→L[ℂ]PhysSC)‖≤1)
    (hC:∀ r x,B*colorLift (U r x)=C r x*B)
    (v:Grid n→PhysSC) (x:Grid n):
    B (nativeTransportedApply k U v x)=
      ∑' r:Alias,liftedKernel k r (C r x (B (v (x+reduce r)))):=by
  have hs:=nativeTransportedRow_summable k U hU v x
  unfold nativeTransportedApply
  rw [B.map_tsum hs]
  apply tsum_congr
  intro r
  have hspin:=congrArg (fun A:PhysSC→L[ℂ]PhysSC=>A (colorLift (U r x) (v (x+reduce r))))
    (B_spin_commute (KOp k r)).eq
  have ho:=congrArg (fun A:PhysSC→L[ℂ]PhysSC=>A (v (x+reduce r))) (hC r x)
  unfold nativeTransportedRow liftedKernel
  change B (spinLift (KOp k r) (colorLift (U r x) (v (x+reduce r))))=
    spinLift (KOp k r) (B (colorLift (U r x) (v (x+reduce r)))) at hspin
  change B (colorLift (U r x) (v (x+reduce r)))=
    C r x (B (v (x+reduce r))) at ho
  rw [hspin,ho]

theorem actual_word_charged_apply (n:ℕ) [NeZero n] (k:ℕ) (eps:ℝ) (base:Vec→U)
    (hb:∀ x,SU (base x)) (v:Grid n→PhysSC) (x:Grid n):
    B (wordNativeApply n k eps base v x)=chargedNativeApply n k eps base (fun y=>B (v y)) x:=by
  unfold wordNativeApply chargedNativeApply
  apply word_charged_kernel_apply
  · intro r y
    exact actualWordOrder_norm n eps base hb y r
  · intro r y
    exact actual_word_charged_order n eps base y r

end
end XuGap.NativeActualWordChargedApply947
#print axioms XuGap.NativeActualWordChargedApply947.actual_word_charged_order
#print axioms XuGap.NativeActualWordChargedApply947.word_charged_kernel_apply
#print axioms XuGap.NativeActualWordChargedApply947.actual_word_charged_apply
