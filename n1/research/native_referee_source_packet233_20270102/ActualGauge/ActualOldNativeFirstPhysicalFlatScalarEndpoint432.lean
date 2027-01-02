import ActualFirstNativePhysicalProductRead432
import ActualOldNativePurePhysicalSmoothCorrector432
import ActualOldNativeBareProjectionPureExactShape432
import ActualOldNativeBandProjectionPureScalar432
import ActualOldNativeProjectionEndpoints432
import ActualOldNativeCompressionProductEndpoint432
import ActualOldNativeCompressionPureResidualZero432
import ActualOldNativePureScalarShape432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
noncomputable section
variable {I J Read:Type}
theorem actualOldNativeFirstPhysicalPureScalarRight432
    {A B:ActualCountableColorPath I J Read}
    {h:ActualOldNativeFixedCountableShape432 A B}{f:I→SU2}{g:J→SU2}
    (hh:ActualOldNativePureScalarShape432 h f g)(i:I)(j:J)(p:B.Path i j):
    ∃z:ℂ,B.coeff i j p=z • (1:Mat3):=by
  obtain ⟨z,_,hz⟩:=hh i j ((h.shape i j).symm p)
  exact ⟨z,by simpa only [Equiv.apply_symm_apply] using hz⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalPureScalarRight432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativeFirstPhysicalFlatScalarAndEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(readX readF:Link n→List Read)(readC:Link m→List Read)(z ζ:ℂ)
    (i j:ActualOldNativeSpinCompression432 n m)
    (r:(actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ).Path i j):
    let A:=actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ
    (∃v:ℂ,A.coeff i j r=v • (1:Mat3)) ∧
      (A.coeff i j r≠0→endSigned (actualOldNativeCompressionFineSite432 L hL hn i)
        (canonicalRoute (A.lift i j r))=actualOldNativeCompressionFineSite432 L hL hn j):=by
  classical
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  let f:Site n→SU2:=fun _=>1
  let g:Site m→SU2:=fun _=>1
  let f':ActualOldNativeSpinSite432 n→SU2:=fun _=>1
  let g':ActualOldNativeSpinSite432 m→SU2:=fun _=>1
  have hs:=actualOldNativePureSmoothPhysicalShape432 L hL hn f g (fun y=>rfl) cutF readX a
  have hp:=actualOldNativeBareProjectionPureExactShape432 cutF f readF 1 a
  have hb:=ActualOldNativePureScalarShape432.one (Read:=Read) f'
  have hh:=actualOldNativeBandProjectionPureScalar432 F g cutC η K readC L a
  have hc:=actualOldNativePureCorrectorPhysicalShape432 1 L (by decide) hL hn f ζ cutF readX a
  have hFrame:actualOldNativePureMixedFrame432 f' g'=fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i):=by funext i;cases i <;> rfl
  rw [←hFrame] at hc
  have hPure:=actualOldNativeCompressionProductPureScalar432 hs hp hb hh hc 0 ζ
  have hA:=actualOldNativeFirstPhysicalPureScalarRight432 hPure i j r
  have es:=actualOldNativeSmoothEndpoint432 L hL hn (fun _=>1) cutF readX a
  have ep:=actualOldNativeBareProjectionEndpoint432 cutF (fun _=>1) readF a
  have eb:=ActualOldNativePathEndpointMod432.one (Read:=Read) (fun i:ActualOldNativeSpinSite432 n=>toNativeSite i.1)
  have eh:=actualOldNativeBandProjectionEndpoint432 L hL hn F (fun _=>1) cutC η K readC a
  have ea:=actualOldNativeCorrectorEndpoint432 1 L (by decide) hL hn ζ (fun _=>1) cutF readX a
  have he:=actualOldNativeCompressionProductEndpoint432 L hL hn es ep eb eh ea 0 ζ
  exact ⟨hA,fun hnz=>actualOldNativePathEndpointCanonical432 he i j r hnz⟩


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalFlatScalarAndEndpoint432
