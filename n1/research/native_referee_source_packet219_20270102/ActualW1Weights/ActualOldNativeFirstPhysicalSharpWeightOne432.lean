import ActualOldNativeCountableThreeListWeightOne432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
open ActualCountableColorPath
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)
variable (ha:0≤a)
include ha

theorem actualSmoothColumnWeightOne432(U:Config n):
    WeightOne432 (actualOldNativeSmoothColorColumn432 L hL hn U cutF readX a):=by
  intro i j p
  apply Real.one_le_exp_iff.mpr
  exact mul_nonneg ha (Nat.cast_nonneg _)

theorem actualBareBlockWeightOne432(A:Op n)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ):
    WeightOne432 (actualOldNativeBarePhysicalBlockBank432 A rad rm stride a):=by
  intro i j p
  apply Real.one_le_exp_iff.mpr
  positivity

theorem actualBareProjectionWeightOne432(cut:NativeSite n)(V:Config n)(rm:Link n→List Read):
    WeightOne432 (actualOldNativeBareInitialCutColorProjectionBank432 cut V rm 1 a):=by
  unfold actualOldNativeBareInitialCutColorProjectionBank432
  dsimp only
  apply weightOneScale432
  apply weightOneAdd432 _ _ weightOneOne432
  apply weightOneScale432
  apply weightOneMul432
  · exact actualBareBlockWeightOne432 a ha _ _ rm 1
  · apply weightOneSeries432
    intro j
    apply weightOneSeries432
    intro r
    split
    · exact weightOneMul432 _ _
        (weightOnePow432 _ (actualBareBlockWeightOne432 a ha _ _ rm 1) j)
        (weightOnePow432 _ (actualBareBlockWeightOne432 a ha _ _ rm 1) r)
    · exact weightOneZero432

theorem actualBandProjectionWeightOne432(U:Config m):
    WeightOne432 (actualOldNativeFirstSmoothBandProjection432 L hL U cutC η K readC a):=by
  unfold actualOldNativeFirstSmoothBandProjection432 actualOldNativeBandProjection432
  dsimp only
  apply weightOneScale432
  apply weightOneAdd432 _ _ weightOneOne432
  apply weightOneMul432
  · intro i j p
    apply Real.one_le_exp_iff.mpr
    positivity
  · apply weightOneSeries432
    intro k
    apply weightOnePow432
    intro i j p
    apply Real.one_le_exp_iff.mpr
    positivity

theorem actualCorrectorWeightOne432(U:Config n)(ζ:ℂ):
    WeightOne432 (actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ U cutF readX a):=by
  intro i j p
  apply Real.one_le_exp_iff.mpr
  exact mul_nonneg ha (Nat.cast_nonneg _)

theorem actualProductWeightOne432(U V:Config n)(W:Config m)(z ζ:ℂ):
    WeightOne432 (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC U V W z ζ):=by
  unfold actualOldNativeFirstPhysicalProduct432 actualOldNativeCompressionProduct432
  apply weightOneMul432
  · apply weightOneAdd432
    · exact actualColorGramWeightOne432 _ _ _ _ z
        (actualSmoothColumnWeightOne432 L hL hn cutF a readX ha U)
        (actualBareProjectionWeightOne432 a ha cutF V readF) weightOneOne432
        (actualBandProjectionWeightOne432 L hL cutC η K a readC ha W)
    · exact weightOneScale432 _ _ weightOneOne432
  · exact actualCorrectorWeightOne432 L hL hn cutF a readX ha U ζ

theorem actualResidualWeightOne432(U V:Config n)(W:Config m)(z ζ:ℂ):
    WeightOne432 (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W z ζ):=by
  intro i j p
  apply one_le_mul_of_one_le_of_one_le
  · exact actualProductWeightOne432 L hL hn cutF cutC η K a readX readF readC ha U V W z ζ i j p
  · apply Real.one_le_exp_iff.mpr
    positivity

theorem actualResolventWeightOne432(U V:Config n)(W:Config m)(z ζ:ℂ):
    WeightOne432 (actualOldNativeFirstPhysicalResolvent432 L hL hn cutF cutC η K a readX readF readC U V W z ζ):=by
  unfold actualOldNativeFirstPhysicalResolvent432 actualOldNativeCompressionCountableInverse432
  exact weightOneMul432 _ _ (actualCorrectorWeightOne432 L hL hn cutF a readX ha U ζ)
    (weightOneSeries432 _ _ (fun k=>weightOnePow432 _
      (actualResidualWeightOne432 L hL hn cutF cutC η K a readX readF readC ha U V W z ζ) k))

theorem actualKTWeightOne432(U V:Config n)(W:Config m)(z:ℂ):
    WeightOne432 (actualOldNativeFirstPhysicalKT432 L hL hn cutF cutC η K a readX readF readC U V W z):=
  actualColorKTWeightOne432 _ _ _ _ _ z
    (actualSmoothColumnWeightOne432 L hL hn cutF a readX ha U)
    (actualBareProjectionWeightOne432 a ha cutF V readF) weightOneOne432
    (actualBandProjectionWeightOne432 L hL cutC η K a readC ha W)
    (actualResolventWeightOne432 L hL hn cutF cutC η K a readX readF readC ha U V W z 0)

theorem actualPrimitiveWeightOne432(U V X:Config n)(W:Config m)(z:ℂ):
    ActualNinePrimitiveWeightOne432 (actualOldNativeFirstPhysicalPrimitive432 L hL hn cutF cutC η K a readX readF readVs readC U V X W z):=
  actualColorDistinctP1WeightOne432 _ _ _ _ _ _ z
    (actualSmoothColumnWeightOne432 L hL hn cutF a readX ha U) weightOneOne432
    (actualBareProjectionWeightOne432 a ha cutF X readVs)
    (actualBandProjectionWeightOne432 L hL cutC η K a readC ha W)
    (actualKTWeightOne432 L hL hn cutF cutC η K a readX readF readC ha U V W z)

theorem actualSharpWeightOne432(U V X:Config n)(W:Config m)(z:ℂ):
    ActualNinePrimitiveWeightOne432 (actualOldNativeFirstPhysicalSharp432 L hL hn cutF cutC η K a readX readF readVs readC U V X W z):=by
  obtain ⟨hplus,hJ,hminus,hP,hPc,hM,hMc,hEp,hEh⟩:=
    actualPrimitiveWeightOne432 L hL hn cutF cutC η K a readX readF readVs readC ha U V X W z
  refine ⟨hplus,hJ,hminus,hP,hPc,hM,hMc,?_,?_⟩
  · apply weightOneAdd432
    · intro i j p
      apply Real.one_le_exp_iff.mpr
      positivity
    · intro i j p
      apply one_le_mul_of_one_le_of_one_le
      · exact hEp i j p
      · apply Real.one_le_exp_iff.mpr
        positivity
  · apply weightOneAdd432
    · intro i j p
      apply Real.one_le_exp_iff.mpr
      positivity
    · intro i j p
      apply one_le_mul_of_one_le_of_one_le
      · exact hEh i j p
      · apply Real.one_le_exp_iff.mpr
        positivity
#print axioms actualSharpWeightOne432
end
end Step17Source.Occupied.Marked
