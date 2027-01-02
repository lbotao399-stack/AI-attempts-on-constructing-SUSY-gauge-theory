import ActualNativeLocalResidualCombinedShortEntryPrice432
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

/-- Combine the two actual short prices into the same residual's
positive value/first envelope. The compensating amplitude is positive,
so no new raw-price budget is purchased. -/
theorem actualNativeLocalResidualCombinedEnvelopeEntryPrice432
    (R:ℝ)(hR:0<R)(f:ActualNativePathField432 A0 Chart)
    (Q:ActualNativeCommonPathJetEnvelope432 A0)(κ:ℝ)(hκ:0≤κ)
    (hf:∀v:Chart,actualNativePathFieldAt432 A0 f v=
      actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
        (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
        (actualOldNativeLocalPrimitiveExp432 v).Ustar 0 ζ)
    (hRaw:ActualNativeCommonFieldJetBound432 A0 f Q (Metric.ball (0:Chart) R))
    (hRes:ActualNativeCommonFieldJetBound432 E0
      (actualOldNativeGroupedResidualField432 F0 L hL hn (fun _=>1) rX a f actualNativeLocalColumnCLM432)
      (actualOldNativeGroupedResidualEnvelope432 F0 L hL hn (fun _=>1) rX a Q κ hκ) (Metric.ball (0:Chart) R))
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
    let E:=actualOldNativeGroupedResidualEnvelope432 F0 L hL hn (fun _=>1) rX a Q κ hκ
    ‖A.coeff i j p c d‖≤(2*‖z‖+‖v‖)*(E.e0 i j p0 c d+E.e1 i j p0 c d):=by
  intro q A hRef p0 E
  have hQ:Q.e0 i j p0 c d≤E.e0 i j p0 c d:=by
    change Q.e0 i j p0 c d≤(actualOldNativeGroupedCompensatorEnvelope432 F0 L hL hn (fun _=>1) rX a κ hκ).e0 i j p0 c d+Q.e0 i j p0 c d
    exact le_add_of_nonneg_left ((actualOldNativeGroupedCompensatorEnvelope432 F0 L hL hn (fun _=>1) rX a κ hκ).pos0 i j p0 c d)
  have h:=actualNativeLocalResidualCombinedShortEntryPrice432 L hL hn cutF cutC η K a ζ R hR f Q E hf hRaw hRes v hv z hz i j p c d
  refine h.trans ?_
  calc
    _≤2*‖z‖*E.e0 i j p0 c d+E.e1 i j p0 c d*‖v‖:=
      add_le_add (mul_le_mul_of_nonneg_left hQ (show 0≤2*‖z‖ by positivity)) le_rfl
    _≤(2*‖z‖+‖v‖)*(E.e0 i j p0 c d+E.e1 i j p0 c d):=by
      nlinarith [mul_nonneg (norm_nonneg v) (E.pos0 i j p0 c d),
        mul_nonneg (norm_nonneg z) (E.pos1 i j p0 c d)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalResidualCombinedEnvelopeEntryPrice432
