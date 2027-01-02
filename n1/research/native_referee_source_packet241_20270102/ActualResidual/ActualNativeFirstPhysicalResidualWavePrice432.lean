import ActualNativeFirstPhysicalProductWavePrice432
import ActualNativeFirstPhysicalResidualWaveDifference432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readX readF:Link n→List Read)(readC:Link m→List Read)(U V:Config n)(W:Config m)(z ζ:ℂ)
local notation "A" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U V W z ζ
local notation "A0" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U V W 0 ζ
local notation "h" => actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U V W U V W z 0 ζ ζ
/-- Exact actual residual wave term at fixed physical fields.
The common zero-wave raw price pays it with factor 2||z||. -/
theorem actualNativeFirstPhysicalResidualWaveEntryPrice432(hz:‖z‖≤1)
    (i j:ActualOldNativeSpinCompression432 n m)
    (p:(actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W z ζ).Path i j)(c d:Fin 3):
    let hR:=actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a readX readF readC U V W U V W z 0 ζ ζ
    ‖(actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W z ζ).coeff i j p c d-
       (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W 0 ζ).coeff i j (hR.shape i j p) c d‖≤
      2*‖z‖*‖(A0).coeff i j ((h).shape i j p) c d‖:=by
  intro hR
  rw [actualNativeFirstPhysicalResidualWaveDifference432 L hL hn cutF cutC η K a readX readF readC U V W z ζ i j p c d,norm_neg]
  exact actualNativeFirstPhysicalProductWaveEntryPrice432 L hL hn cutF cutC η K a readX readF readC U V W z ζ hz i j p c d
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeFirstPhysicalResidualWaveEntryPrice432
