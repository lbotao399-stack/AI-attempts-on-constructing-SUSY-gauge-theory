import ActualOldNativeFirstPhysicalContourFiniteBank432
import ActualOldNativePurePhysicalSmoothCorrector432
import ActualOldNativeBareProjectionPureExactShape432
import ActualOldNativeBandProjectionPureScalar432
import ActualOldNativeProjectionEndpoints432
import ActualOldNativeCompressionProductEndpoint432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
def actualOldNativePureHeldPairPhysical432(f:Site n→SU2)(g:Site m→SU2):ActualOldNativeHeldPair432 n m:=
  ⟨gaugeFrame f (fun _=>1),gaugeFrame g (fun _=>1),gaugeFrame f (fun _=>1),gaugeFrame f (fun _=>1)⟩

theorem actualOldNativePurePhysicalAlignedResidualZero432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)
    (cutF:NativeSite n)(cutC:NativeSite m)
    (η K a:ℝ)(readX readF:Link n→List Read)(readC:Link m→List Read)(ζ:ℂ)
    (i j:ActualOldNativeSpinCompression432 n m)
    (p:(actualOldNativeFirstAlignedResidual432 L hL hn (actualOldNativePureHeldPairPhysical432 f g) cutF cutC η K a readX readF readC 0 ζ).Path i j):
    (actualOldNativeFirstAlignedResidual432 L hL hn (actualOldNativePureHeldPairPhysical432 f g) cutF cutC η K a readX readF readC 0 ζ).coeff i j p=0:=by
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  let f':ActualOldNativeSpinSite432 n→SU2:=fun i=>f i.1
  let g':ActualOldNativeSpinSite432 m→SU2:=fun i=>g i.1
  have hs:=actualOldNativePureSmoothPhysicalShape432 L hL hn f g hfg cutF readX a
  have hp:=actualOldNativeBareProjectionPureExactShape432 cutF f readF 1 a
  have hb:=ActualOldNativePureScalarShape432.one (Read:=Read) f'
  have hh:=actualOldNativeBandProjectionPureScalar432 F g cutC η K readC L a
  have hc:=actualOldNativePureCorrectorPhysicalShape432 1 L (by decide) hL hn f ζ cutF readX a
  have hFrame:actualOldNativePureMixedFrame432 f' g'=fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i):=by
    funext i
    cases i with
    | inl _=>rfl
    | inr i=>exact (hfg i.val.1).symm
  rw [←hFrame] at hc
  have hPure:=actualOldNativeCompressionProductPureScalar432 hs hp hb hh hc 0 ζ
  rw [hFrame] at hPure
  have es:=actualOldNativeSmoothEndpoint432 L hL hn (fun _=>1) cutF readX a
  have ep:=actualOldNativeBareProjectionEndpoint432 cutF (fun _=>1) readF a
  have eb:=ActualOldNativePathEndpointMod432.one (Read:=Read) (fun i:ActualOldNativeSpinSite432 n=>toNativeSite i.1)
  have eh:=actualOldNativeBandProjectionEndpoint432 L hL hn F (fun _=>1) cutC η K readC a
  have ea:=actualOldNativeCorrectorEndpoint432 1 L (by decide) hL hn ζ (fun _=>1) cutF readX a
  have hEnd:=actualOldNativeCompressionProductEndpoint432 L hL hn es ep eb eh ea 0 ζ
  exact actualOldNativeCompressionPureResidualZeroOfEndpoint432 _ L hL hn f readX a hPure hEnd i j p

theorem actualOldNativeFlatHeldPairPhysical432:
    actualOldNativePureHeldPairPhysical432 (fun _:Site n=>1) (fun _:Site m=>1)=actualOldNativePostFlatHeldPair432:=by
  unfold actualOldNativePureHeldPairPhysical432 actualOldNativePostFlatHeldPair432
  rw [actualOldNativeFlatGaugeIdentity432,actualOldNativeFlatGaugeIdentity432]

theorem actualOldNativeFlatAlignedResidualZero432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readX readF:Link n→List Read)(readC:Link m→List Read)(ζ:ℂ)
    (i j:ActualOldNativeSpinCompression432 n m)
    (p:(actualOldNativeFirstAlignedResidual432 L hL hn actualOldNativePostFlatHeldPair432 cutF cutC η K a readX readF readC 0 ζ).Path i j):
    (actualOldNativeFirstAlignedResidual432 L hL hn actualOldNativePostFlatHeldPair432 cutF cutC η K a readX readF readC 0 ζ).coeff i j p=0:=by
  have h:=actualOldNativePurePhysicalAlignedResidualZero432 L hL hn (fun _=>1) (fun _=>1) (fun _=>rfl)
    cutF cutC η K a readX readF readC ζ
  rw [actualOldNativeFlatHeldPairPhysical432] at h
  exact h i j p
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePurePhysicalAlignedResidualZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatAlignedResidualZero432
