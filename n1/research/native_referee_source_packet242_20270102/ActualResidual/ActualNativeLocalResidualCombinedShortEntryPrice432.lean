import ActualNativeLocalPhysicalLiteralFieldCoeff432
import ActualNativeFirstPhysicalResidualWavePrice432
import ActualNativeCommonFieldLabelSlope432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(ζ:ℂ)
local notation "Chart"=>ActualOldNativeLocalPrimitiveChart432 n m
local notation "rX"=>(actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF"=>(actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC"=>(actualOldNativeLocalCoarseRead432 (n:=n))
local notation "A0"=>actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ
local notation "F0"=>actualOldNativeCompressionRawFlatFromShape432
  (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
    (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) 0 0 ζ ζ)
local notation "E0"=>actualOldNativeCompressionGroupedResidual432 F0 L hL hn (fun _=>1) rX a

/-- Actual chart value price: compare the literal residual at source z
to its zero-wave same-field label, then from the *same* genuine
zero-wave raw/residual chart to exact flat zero. All read and label
composition is the original complete shape. The one positive source
can be summed before periods without a field-dependent supremum. -/
theorem actualNativeLocalResidualCombinedShortEntryPrice432
    (R:ℝ)(hR:0<R)(f:ActualNativePathField432 A0 Chart)
    (Q:ActualNativeCommonPathJetEnvelope432 A0)(E:ActualNativeCommonPathJetEnvelope432 E0)
    (hf:∀v:Chart,actualNativePathFieldAt432 A0 f v=
      actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
        (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
        (actualOldNativeLocalPrimitiveExp432 v).Ustar 0 ζ)
    (hRaw:ActualNativeCommonFieldJetBound432 A0 f Q (Metric.ball (0:Chart) R))
    (hRes:ActualNativeCommonFieldJetBound432 E0
      (actualOldNativeGroupedResidualField432 F0 L hL hn (fun _=>1) rX a f actualNativeLocalColumnCLM432)
      E (Metric.ball (0:Chart) R))
    (v:Chart)(hv:v∈Metric.ball (0:Chart) R)(z:ℂ)(hz:‖z‖≤1)
    (i j:ActualOldNativeSpinCompression432 n m)
    (p:(actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a rX rF rC
      (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
      (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ).Path i j)(c d:Fin 3):
    let q:=actualOldNativeLocalPrimitiveExp432 v
    let A:=actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a rX rF rC q.Vcolumn q.Vf q.Ustar z ζ
    let hRef:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
      q.Vcolumn q.Vf q.Ustar (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ
    let p0:=hRef.shape i j p
    ‖A.coeff i j p c d‖≤2*‖z‖*Q.e0 i j p0 c d+E.e1 i j p0 c d*‖v‖:=by
  intro q A hRef p0
  let h0x:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) q.Vcolumn q.Vf q.Ustar 0 0 ζ ζ
  let hx:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
      q.Vcolumn q.Vf q.Ustar q.Vcolumn q.Vf q.Ustar z 0 ζ ζ
  have hchain:h0x.shape i j p0=hx.shape i j p:=
    actualOldNativeFirstPhysicalProductShapeComp432 L hL hn cutF cutC η K a rX rF rC
      q.Vcolumn q.Vf q.Ustar (fun _=>1) (fun _=>1) (fun _=>1) q.Vcolumn q.Vf q.Ustar z 0 0 ζ ζ ζ i j p
  let g:=actualOldNativeGroupedResidualField432 F0 L hL hn (fun _=>1) rX a f actualNativeLocalColumnCLM432
  have hzero:g i j p0 (0:Chart) c d=0:=by
    have hE:=actualNativeLocalPhysicalResidualCoeffAtLiteral432 L hL hn cutF cutC η K a 0 ζ f hf 0 i j p0
    have hZ:=actualNativeLocalPrimitiveExpZeroFields432 (n:=n) (m:=m)
    change g i j p0 (0:Chart)=_ at hE
    rw [hZ.1,hZ.2.1,hZ.2.2] at hE
    have hh:=actualOldNativeFirstPhysicalFlatResidualZero432 L hL hn cutF cutC η K a rX rF rC ζ i j
      ((actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a rX rF rC
        (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) 0 0 ζ ζ).shape i j p0)
    exact congrArg (fun M:ActualColorBlock=>M c d) (hE.trans hh)
  have hSlope:=actualNativeCommonFieldLabelSlope432 E0 g E _ (convex_ball _ _) hRes i j p0 c d 0 v
    (Metric.mem_ball_self hR) hv
  rw [hzero,sub_zero,sub_zero] at hSlope
  have hRawv:=hRaw.value i j p0 c d v hv
  have hRawEval:=actualNativeLocalPhysicalRawCoeffAtLiteral432 L hL hn cutF cutC η K a 0 ζ f hf v i j p0
  have hResEval:=actualNativeLocalPhysicalResidualCoeffAtLiteral432 L hL hn cutF cutC η K a 0 ζ f hf v i j p0
  let B:=actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a rX rF rC q.Vcolumn q.Vf q.Ustar 0 ζ
  let D:=actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC q.Vcolumn q.Vf q.Ustar 0 ζ
  change f i j p0 v=D.coeff i j (h0x.shape i j p0) at hRawEval
  change g i j p0 v=B.coeff i j (h0x.shape i j p0) at hResEval
  rw [hRawEval,hchain] at hRawv
  rw [hResEval,hchain] at hSlope
  have hWave:=actualNativeFirstPhysicalResidualWaveEntryPrice432 L hL hn cutF cutC η K a rX rF rC q.Vcolumn q.Vf q.Ustar z ζ hz i j p c d
  change ‖A.coeff i j p c d-B.coeff i j (hx.shape i j p) c d‖≤2*‖z‖*‖D.coeff i j (hx.shape i j p) c d‖ at hWave
  calc
    _=‖(A.coeff i j p c d-B.coeff i j (hx.shape i j p) c d)+B.coeff i j (hx.shape i j p) c d‖:=by rw [sub_add_cancel]
    _≤‖A.coeff i j p c d-B.coeff i j (hx.shape i j p) c d‖+‖B.coeff i j (hx.shape i j p) c d‖:=norm_add_le _ _
    _≤2*‖z‖*Q.e0 i j p0 c d+E.e1 i j p0 c d*‖v‖:=
      add_le_add (hWave.trans (mul_le_mul_of_nonneg_left hRawv (by positivity))) hSlope
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalResidualCombinedShortEntryPrice432
