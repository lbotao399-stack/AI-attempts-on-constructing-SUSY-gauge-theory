import ActualFirstNativePrimitiveReadFixedShapeBridge432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "Comp" => ActualOldNativeSpinCompression432 n m
/-- Same actual canonical compensating term for two raw banks on one
field and one immutable flat bank; shape chain and actual lift decide
the exact repeated label. No numerical coefficient assumptions. -/
theorem actualNativeGroupedResidualSameFieldDifference432
    {A B C:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    (hAB:ActualOldNativeFixedCountableShape432 A B)
    (hAC:ActualOldNativeFixedCountableShape432 A C)
    (hBC:ActualOldNativeFixedCountableShape432 B C)
    (hc:ActualOldNativeShapeComp432 hAB hBC hAC)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)(rm:Link n→List Read)(a:ℝ)
    (i j:ActualOldNativeSpinCompression432 n m)(p:A.Path i j)(c d:Fin 3):
    let F:=actualOldNativeCompressionRawFlatFromShape432 hAC
    let Q:=actualOldNativeCompressionRawFlatFromShape432 hBC
    let hR:=actualOldNativeCompressionResidualShape432 (A:=F) (B:=Q) hAB L hL hn U U rm a
    (actualOldNativeCompressionGroupedResidual432 F L hL hn U rm a).coeff i j p c d-
      (actualOldNativeCompressionGroupedResidual432 Q L hL hn U rm a).coeff i j (hR.shape i j p) c d=
      -(A.coeff i j p c d-B.coeff i j (hAB.shape i j p) c d):=by
  intro F Q hR
  let root:=actualOldNativeCompressionFineSite432 L hL hn i
  let T:=C.coeff i j (hAC.shape i j p)*actualOldNativeAdjointBlock432
      (signedTransport U root (canonicalRoute (A.lift i j p)))
  change (T-A.coeff i j p) c d-
    (C.coeff i j (hBC.shape i j (hAB.shape i j p))*actualOldNativeAdjointBlock432
      (signedTransport U root (canonicalRoute (B.lift i j (hAB.shape i j p))))-B.coeff i j (hAB.shape i j p)) c d=_
  rw [hc i j p,←hAB.sameLift i j p]
  change (T-A.coeff i j p) c d-(T-B.coeff i j (hAB.shape i j p)) c d=_
  simp only [Matrix.sub_apply]
  ring

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readX readF:Link n→List Read)(readC:Link m→List Read)(U V:Config n)(W:Config m)(z ζ:ℂ)
local notation "A" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U V W z ζ
local notation "A0" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U V W 0 ζ
local notation "h" => actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U V W U V W z 0 ζ ζ
theorem actualNativeFirstPhysicalResidualWaveDifference432
    (i j:ActualOldNativeSpinCompression432 n m)
    (p:(actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W z ζ).Path i j)(c d:Fin 3):
    let hR:=actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a readX readF readC U V W U V W z 0 ζ ζ
    (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W z ζ).coeff i j p c d-
       (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W 0 ζ).coeff i j (hR.shape i j p) c d=
      -((A).coeff i j p c d-(A0).coeff i j ((h).shape i j p) c d):=by
  let hAC:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U V W (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ
  let hBC:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC U V W (fun _=>1) (fun _=>1) (fun _=>1) 0 0 ζ ζ
  exact actualNativeGroupedResidualSameFieldDifference432 (h) hAC hBC
    (actualOldNativeFirstPhysicalProductShapeComp432 L hL hn cutF cutC η K a readX readF readC U V W U V W (fun _=>1) (fun _=>1) (fun _=>1) z 0 0 ζ ζ ζ)
    L hL hn U readX a i j p c d
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeGroupedResidualSameFieldDifference432
#print axioms Step17Source.Occupied.Marked.actualNativeFirstPhysicalResidualWaveDifference432
