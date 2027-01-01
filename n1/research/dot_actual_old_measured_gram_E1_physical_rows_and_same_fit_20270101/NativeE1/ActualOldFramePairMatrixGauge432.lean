import ActualOldFramePathMatrixGauge432
import OriginalActualPhysicalFlatSymbolEntry851

/-! Unified dependency rebind: original reverseGaugeRoute/actualGaugeReverseEnd imported, not redeclared. Literal actualFramePairMatrix
core split. All three actual rooted members use original ordered
path endpoint receipts; common-root conjugation exact for all a. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I J:Type}

def actualFramePairMatrix (Ubar:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(x u:I)(o:J):Mat2:=
  actualFramePathMatrix Ubar a W.root (W.preliminary x)*
    actualFramePathMatrix Ubar a (W.site x) (W.pair x u o)*
    actualFramePathMatrix Ubar a (endSigned W.root (W.preliminary u))
      (reverseGaugeRoute (W.preliminary u))

theorem actualOldFramePairMatrixGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (W:ActualFramePairRoutes n I J)(x u:I)(o:J)
    (hpre:∀i,endSigned W.root (W.preliminary i)=W.site i)
    (hpair:∀i j o,endSigned (W.site i) (W.pair i j o)=W.site j):
    actualFramePairMatrix (actualOldJetGaugeField432 g U) W (actualOldFrameInputGauge432 g a) x u o=
      fundamental (g W.root)*actualFramePairMatrix U W a x u o*fundamental ((g W.root)⁻¹):=by
  unfold actualFramePairMatrix
  have hr:endSigned (W.site u) (reverseGaugeRoute (W.preliminary u))=W.root:=by
    rw [←hpre u,actualGaugeReverseEnd]
  simp only [actualOldFramePathMatrixGauge432,hpre,hpair,hr]
  let A:=actualFramePathMatrix U a W.root (W.preliminary x)
  let B:=actualFramePathMatrix U a (W.site x) (W.pair x u o)
  let C:=actualFramePathMatrix U a (W.site u) (reverseGaugeRoute (W.preliminary u))
  change (fundamental (g W.root)*A*fundamental (g (W.site x))⁻¹)*
    (fundamental (g (W.site x))*B*fundamental (g (W.site u))⁻¹)*
    (fundamental (g (W.site u))*C*fundamental (g W.root)⁻¹)=
      fundamental (g W.root)*(A*B*C)*fundamental (g W.root)⁻¹
  rw [show (fundamental (g W.root)*A*fundamental (g (W.site x))⁻¹)*
    (fundamental (g (W.site x))*B*fundamental (g (W.site u))⁻¹)*
    (fundamental (g (W.site u))*C*fundamental (g W.root)⁻¹)=
    fundamental (g W.root)*A*(fundamental (g (W.site x))⁻¹*fundamental (g (W.site x)))*
      B*(fundamental (g (W.site u))⁻¹*fundamental (g (W.site u)))*C*fundamental (g W.root)⁻¹ by noncomm_ring,
    actualOldFundProductInv432,actualOldFundProductInv432,mul_one,mul_one]
  noncomm_ring

variable [Fintype I]
theorem actualOldOrderedFramePairMatrixGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder):
    actualFramePairMatrix (actualOldJetGaugeField432 g U) (actualOrderedFrameTable r lift σ)
      (actualOldFrameInputGauge432 g a) x u o=
      fundamental (g r)*actualFramePairMatrix U (actualOrderedFrameTable r lift σ) a x u o*
        fundamental ((g r)⁻¹):=by
  apply actualOldFramePairMatrixGauge432
  · intro i
    exact actualOrderedRouteEndpoint r σ (lift i)
  · intro i j o
    exact actualOrderedRelativeEndpoint r o (lift i) (lift j)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedFramePairMatrixGauge432
