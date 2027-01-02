import ActualNativeCompressionProductWaveDegree432
import ActualNativeWaveScalarPrice432
import ActualNativeFirstPhysicalProductWaveShape432
namespace Step17Source.Occupied.Marked
open scoped Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {I J Read:Type}{A B:ActualCountableColorPath I J Read}
theorem ActualNativeWaveDegree432.entryPrice
    {h:ActualOldNativeFixedCountableShape432 A B}{z:ℂ}
    (hD:ActualNativeWaveDegree432 h (Complex.exp (z/2)) 2)(hz:‖z‖≤1)
    (i:I)(j:J)(p:(A).Path i j)(c d:Fin 3):
    ‖(A).coeff i j p c d-B.coeff i j ((h).shape i j p) c d‖≤
      2*‖z‖*‖B.coeff i j ((h).shape i j p) c d‖:=by
  obtain ⟨k,hk,he⟩:=hD i j p
  rw [he,Matrix.smul_apply,smul_eq_mul]
  rw [show Complex.exp (z/2)^k*B.coeff i j ((h).shape i j p) c d-B.coeff i j ((h).shape i j p) c d=
    (Complex.exp (z/2)^k-1)*B.coeff i j ((h).shape i j p) c d by ring,norm_mul]
  exact mul_le_mul_of_nonneg_right (actualNativeWaveHalfPowSubOne432 z hz k hk) (norm_nonneg _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualNativeWaveDegree432.entryPrice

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
/-- Exact source wave sensitivity on the literal original physical
same-field path registration. No assumptions on the numerical gauge
field and no substitution across different physical labels. -/
theorem actualNativeFirstPhysicalProductWaveDegree432:
    ActualNativeWaveDegree432 h (Complex.exp (z/2)) 2:=by
  rw [actualNativeFirstPhysicalProductWaveShape432 L hL hn cutF cutC η K a readX readF readC U V W z ζ]
  exact actualNativeCompressionProductWaveDegree432 _ _ _ _ _ z ζ

theorem actualNativeFirstPhysicalProductWaveEntryPrice432(hz:‖z‖≤1)
    (i j:ActualOldNativeSpinCompression432 n m)(p:(A).Path i j)(c d:Fin 3):
    ‖(A).coeff i j p c d-(A0).coeff i j ((h).shape i j p) c d‖≤2*‖z‖*‖(A0).coeff i j ((h).shape i j p) c d‖:=
  (actualNativeFirstPhysicalProductWaveDegree432 L hL hn cutF cutC η K a readX readF readC U V W z ζ).entryPrice hz i j p c d


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeFirstPhysicalProductWaveEntryPrice432
