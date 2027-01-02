import ActualOldNativeFirstPhysicalRawProductGauge432
import ActualOldNativeFirstPhysicalFlatScalarEndpoint432
import ActualOldNativePhysicalResidualGaugeShapeJoin432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

/-- Actual original physical raw and flat grouping, with the same
canonical shape used by the direct physical read equality. -/
theorem actualOldNativeFirstPhysicalResidualGauge432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (U V:Config n)(W:Config m)(f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(readX readF:Link n→List Read)(readC:Link m→List Read)(z ζ:ℂ):
    ActualOldNativeGaugeShape432
      (actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a readX readF readC
        (gaugeFrame f U) (gaugeFrame f V) (gaugeFrame g W) U V W z z ζ ζ)
      (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>f (actualOldNativeCompressionFineSite432 L hL hn j)):=by
  let hAB:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC
    (gaugeFrame f U) (gaugeFrame f V) (gaugeFrame g W) U V W z z ζ ζ
  let hAC:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC
    (gaugeFrame f U) (gaugeFrame f V) (gaugeFrame g W) (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ
  let hBC:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC
    U V W (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ
  have hc:ActualOldNativeShapeComp432 hAB hBC hAC:=actualOldNativeFirstPhysicalProductShapeComp432 L hL hn cutF cutC η K a readX readF readC
    (gaugeFrame f U) (gaugeFrame f V) (gaugeFrame g W) U V W
    (fun _=>1) (fun _=>1) (fun _=>1) z z 0 ζ ζ ζ
  have hs:=actualOldNativeFirstPhysicalRawProductGauge432 L hL hn U V W f g hfg cutF cutC η K a readX readF readC z ζ
  exact actualOldNativePhysicalResidualGaugeShapeJoin432 hAB hAC hBC hc L hL hn U f readX a hs
    (fun i j r=>(actualOldNativeFirstPhysicalFlatScalarAndEndpoint432 L hL hn cutF cutC η K a readX readF readC z ζ i j r).1)
    (fun i j r=>(actualOldNativeFirstPhysicalFlatScalarAndEndpoint432 L hL hn cutF cutC η K a readX readF readC z ζ i j r).2)

#print axioms actualOldNativeFirstPhysicalResidualGauge432
end
end Step17Source.Occupied.Marked
