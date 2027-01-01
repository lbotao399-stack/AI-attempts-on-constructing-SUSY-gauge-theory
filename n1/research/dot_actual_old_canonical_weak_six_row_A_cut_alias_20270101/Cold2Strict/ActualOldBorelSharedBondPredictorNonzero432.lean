import ActualOldWeakSharedBankPhysicalComplete432

/-! A genuine already chosen original Borel shared T may use
different true comparison gauges at its two sites for the
weak bound. Orthogonal full-color return preserves the bound
in the actual common bond gauge. No re-fit of Borel frames. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldExistingFrameAnyGaugeChord432(z:FrameVec I)(u v:SU2)(B:ℝ)(hB:0≤B)
    (h:∀p:FrameSlot I,|actualOldFrameLogGauge432 u z p|≤B)(x:I):
    chord (actualFrameExpGroup (fun c=>actualOldFrameLogGauge432 v z (x,c)))≤Real.sqrt 3*B:=by
  have hh:=actualOldFrameGaugeLogChordCap432 u⁻¹ v (actualOldFrameLogGauge432 u z) B hB h x
  have he:=actualOldFrameLogGaugeInverse432 u⁻¹ z
  rw [inv_inv] at he
  rwa [he] at hh

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {L J:ℕ}

theorem actualOldBorelSharedBondPredictorNonzero432(hL:0<L)
    (gb:Site N.val→SU2)(U:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (uL uR:SU2)(B εU:ℝ)(hB:0≤B)
    (hZL:∀p:FrameSlot I,|actualOldFrameLogGauge432 uL D.zL p|≤B)
    (hZR:∀p:FrameSlot I,|actualOldFrameLogGauge432 uR D.zR p|≤B)
    (hread:∀d:ActualFirstVariableOffsetChoice L J,
      ∀e∈routeStoredLinks D.rootL (actualOrderedLiftRoute D.σL (D.lift (D.member d))) ++
        routeStoredLinks (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
          (List.replicate L (.inl D.axis)) ++
        routeStoredLinks (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift (D.member d))))
          (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))),
        chord (actualOldJetGaugeField432 gb U e)≤εU)
    (hdelay:∀d:ActualFirstVariableOffsetChoice L J,4*(Real.sqrt 3*B)+
      (((actualOrderedLiftRoute D.σL (D.lift (D.member d))).length:ℝ)+L+
        (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))).length)*εU<1):
    actualOldDirectReferencePredictorMatrix432 N U D≠0:=
  actualOldProtectedPredictorNonzeroFromWeakReads432 N hL gb U D (Real.sqrt 3*B) εU
    (actualOldExistingFrameAnyGaugeChord432 D.zL uL (gb D.rootL) B hB hZL)
    (actualOldExistingFrameAnyGaugeChord432 D.zR uR (gb D.rootR) B hB hZR)
    hread hdelay
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBorelSharedBondPredictorNonzero432
