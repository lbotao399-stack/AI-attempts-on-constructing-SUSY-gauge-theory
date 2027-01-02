import ActualOldNativePhysicalPrimitiveContinuous432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
open ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]{Read Z:Type}[MeasurableSpace Z]
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m):=Classical.decEq _
theorem actualOldNativeSmoothColumnCoeffMeasurable432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (U0:Config n)(U:Z→Config n)(hU:Measurable U)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeSmoothColorColumn432 L hL hn U0 cut rm a)
      (fun z=>actualOldNativeSmoothColorColumn432 L hL hn (U z) cut rm a)
      (fun z=>actualOldNativeSmoothColumnShape432 L hL hn U0 (U z) cut rm a):=by
  intro x y p c d
  let route:=actualOldNativeSmoothPathRoute432 L p
  by_cases h:endSigned x.1 route=fineCenter L hL hn y.1 ∧ x.2=y.2
  · change Measurable (fun z=>(if endSigned x.1 route=fineCenter L hL hn y.1 ∧ x.2=y.2 then
        (actualOldNativeSmoothColumnScalar432 L*actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route)) •
          (fun c d=>(adjColor (signedTransport (U z) x.1 route) c d:ℂ))
        else (0:ActualColorBlock)) c d)
    simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      ((actualOldNativeAdjColorContinuous432 c d).measurable.comp
        ((actualOldNativeSignedTransportMeasurable432 x.1 route).comp hU)))
  · change Measurable (fun z=>(if endSigned x.1 route=fineCenter L hL hn y.1 ∧ x.2=y.2 then
        (actualOldNativeSmoothColumnScalar432 L*actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route)) •
          (fun c d=>(adjColor (signedTransport (U z) x.1 route) c d:ℂ))
        else (0:ActualColorBlock)) c d)
    simp only [if_neg h]
    exact measurable_const
theorem actualOldNativeBareBlockCoeffMeasurable432(A:Op n)(B:Z→Op n) (hB:∀i j,Measurable (fun z=>B z i j))(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ): ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeBarePhysicalBlockBank432 A rad rm stride a) (fun z=>actualOldNativeBarePhysicalBlockBank432 (B z) rad rm stride a) (fun z=>actualOldNativeBareBlockShape432 A (B z) rad rm stride a):= fun i j _ c d=>hB (i.1,i.2,c) (j.1,j.2,d)
theorem actualOldNativeBareProjectionCoeffMeasurable432 (U0:Config n)(U:Z→Config n)(hU:Measurable U)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ): ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeBareInitialCutColorProjectionBank432 cut U0 rm stride a) (fun z=>actualOldNativeBareInitialCutColorProjectionBank432 cut (U z) rm stride a) (fun z=>actualOldNativeBareProjectionShape432 cut U0 (U z) rm stride a):=by
  let k:=actualOldNativeBareBlockLength432
  have hH:=actualOldNativeBareBlockCoeffMeasurable432 (actualOldNativeBareCutH432 cut U0) (fun z=>actualOldNativeBareCutH432 cut (U z)) (fun i j=>by
      have he:Continuous (fun A:Op n=>A i j):=(continuous_apply j).comp (continuous_apply i)
      exact (he.comp (actualOldNativeBareCutHContinuous432 cut)).measurable.comp hU) 1 rm stride a
  have hT:=actualOldNativeBareBlockCoeffMeasurable432 (actualOldNativeBareCutSlack432 cut U0) (fun z=>actualOldNativeBareCutSlack432 cut (U z)) (fun i j=>by
      have he:Continuous (fun A:Op n=>A i j):=(continuous_apply j).comp (continuous_apply i)
      exact (he.comp (actualOldNativeBareCutSlackContinuous432 cut)).measurable.comp hU) 2 rm stride a
  have hD:=actualOldNativeBareBlockCoeffMeasurable432 (actualOldNativeBareCutCappedPower432 cut U0 k) (fun z=>actualOldNativeBareCutCappedPower432 cut (U z) k) (fun i j=>by
      have he:Continuous (fun A:Op n=>A i j):=(continuous_apply j).comp (continuous_apply i)
      exact (he.comp (actualOldNativeBareCutCappedPowerContinuous432 cut k)).measurable.comp hU) (2*k) rm stride a
  unfold actualOldNativeBareProjectionShape432 actualOldNativeBareInitialCutColorProjectionBank432
  dsimp only
  apply actualOldNativeFixedCoeffScaleMeasurable432
  apply actualOldNativeFixedCoeffAddMeasurable432
  · exact actualOldNativeFixedCoeffConstMeasurable432 _
  · apply actualOldNativeFixedCoeffScaleMeasurable432
    apply actualOldNativeFixedCoeffMulMeasurable432
    · exact hH
    · apply actualOldNativeFixedCoeffSeriesMeasurable432
      intro j
      apply actualOldNativeFixedCoeffSeriesMeasurable432
      intro r
      apply actualOldNativeFixedCoeffConditionalMeasurable432
      · exact actualOldNativeFixedCoeffMulMeasurable432 _ _ (actualOldNativeFixedCoeffPowMeasurable432 _ hD j) (actualOldNativeFixedCoeffPowMeasurable432 _ hT r)
      · exact actualOldNativeFixedCoeffConstMeasurable432 _
theorem actualOldNativeBandDifferenceEntryMeasurable432(U:Z→Config n)(hU:Measurable U)
    (x:Site n)(p:ActualOldNativeTwoBandPaths432)(c d:Fin 3):
    Measurable (fun z=>actualOldNativeBandColorDifference432 (U z) x p c d):=
  (actualOldNativeAdjointPathEntryMeasurable432 U hU x (actualOldNativeBandJoinedRoute432 p) c d).sub
    (actualOldNativeAdjointPathEntryMeasurable432 U hU x (actualOldNativeBandComparisonRoute432 p) c d)
theorem actualOldNativeBandCappedEntryMeasurable432(U:Z→Config n)(hU:Measurable U)
    (x:Site n)(η K:ℝ)(p:ActualOldNativeTwoBandPaths432)(c d:Fin 3):
    Measurable (fun z=>actualOldNativeBandCappedDifference432 (U z) x η K p c d):=by
  have hHS:Measurable (fun z=>actualOldNativeBandColorHSsq432 (actualOldNativeBandColorDifference432 (U z) x p)):=by
    unfold actualOldNativeBandColorHSsq432
    exact Finset.measurable_fun_sum _ (fun i _=>Finset.measurable_fun_sum _
      (fun j _=>(actualOldNativeBandDifferenceEntryMeasurable432 U hU x p i j).norm.pow_const (2:ℕ)))
  have hP:Continuous actualOldNativeBareBlockProfile432:=by
    unfold actualOldNativeBareBlockProfile432
    exact Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const _)
  have hm:=Complex.continuous_ofReal.measurable.comp (hP.measurable.comp (hHS.div_const (actualOldNativeBandDifferenceScale432 η K p)))
  exact hm.mul (actualOldNativeBandDifferenceEntryMeasurable432 U hU x p c d)
theorem actualOldNativeBandTransportCoeffMeasurable432(F G:LiftVector→Fin 4→Fin 4→ℂ)
    (U0:Config n)(U:Z→Config n)(hU:Measurable U)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeBandTransport432 F U0 cut rm stride a)
      (fun z=>actualOldNativeBandTransport432 G (U z) cut rm stride a)
      (fun z=>actualOldNativeBandTransportShape432 F G U0 (U z) cut rm stride a):=by
  intro x y p c d
  let route:=actualOldNativeBandRoute432 p
  change Measurable (fun z=>(if endSigned x.1 route=y.1 then
    (G p.1 x.2 y.2/24*actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route)) •
      actualOldNativeAdjointBlock432 (signedTransport (U z) x.1 route) else 0) c d)
  by_cases h:endSigned x.1 route=y.1
  · simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualOldNativeAdjointPathEntryMeasurable432 U hU x.1 route c d)
  · simp only [if_neg h]
    exact measurable_const
theorem actualOldNativeBandErrorCoeffMeasurable432(F G:LiftVector→Fin 4→Fin 4→ℂ)
    (U0:Config n)(U:Z→Config n)(hU:Measurable U)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeBandError432 F U0 cut η K rm stride a)
      (fun z=>actualOldNativeBandError432 G (U z) cut η K rm stride a)
      (fun z=>actualOldNativeBandErrorShape432 F G U0 (U z) cut η K rm stride a):=by
  intro x y p c d
  let route:=actualOldNativeBandJoinedRoute432 p.1
  change Measurable (fun z=>(if endSigned x.1 route=y.1 then
    (G p.1.1.1 x.2 p.2*G p.1.2.1 p.2 y.2/(24:ℂ)^2*
      actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route)) •
      actualOldNativeBandCappedDifference432 (U z) x.1 η K p.1 else 0) c d)
  by_cases h:endSigned x.1 route=y.1
  · simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualOldNativeBandCappedEntryMeasurable432 U hU x.1 η K p.1 c d)
  · simp only [if_neg h]
    exact measurable_const
theorem actualOldNativeBandProjectionCoeffMeasurable432(F G:LiftVector→Fin 4→Fin 4→ℂ)
    (U0:Config n)(U:Z→Config n)(hU:Measurable U)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeBandProjection432 F U0 cut η K rm stride a)
      (fun z=>actualOldNativeBandProjection432 G (U z) cut η K rm stride a)
      (fun z=>actualOldNativeBandProjectionShape432 F G U0 (U z) cut η K rm stride a):=by
  have hT:=actualOldNativeBandTransportCoeffMeasurable432 F G U0 U hU cut rm stride a
  have hE:=actualOldNativeBandErrorCoeffMeasurable432 F G U0 U hU cut η K rm stride a
  unfold actualOldNativeBandProjection432 actualOldNativeBandProjectionShape432
  dsimp only
  apply actualOldNativeFixedCoeffScaleMeasurable432
  apply actualOldNativeFixedCoeffAddMeasurable432
  · exact actualOldNativeFixedCoeffConstMeasurable432 _
  · apply actualOldNativeFixedCoeffMulMeasurable432
    · exact hT
    · apply actualOldNativeFixedCoeffSeriesMeasurable432
      intro k
      exact actualOldNativeFixedCoeffPowMeasurable432 _ hE k
theorem actualOldNativeCorrectorCoeffMeasurable432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m) (ζ ξ:ℂ)(U0:Config n)(U:Z→Config n)(hU:Measurable U)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ): ActualOldNativeFixedCoeffMeasurable432 (actualOldNativeCompressionCorrector432 W L hW hL hn ζ U0 cut rm a) (fun z=>actualOldNativeCompressionCorrector432 W L hW hL hn ξ (U z) cut rm a) (fun z=>actualOldNativeCorrectorShape432 W L hW hL hn ζ ξ U0 (U z) cut rm a):=by
  intro i j p c d
  let x:=actualOldNativeCompressionFineSite432 L hL hn i
  let route:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)
  change Measurable (fun z=>(if endSigned x route=actualOldNativeCompressionFineSite432 L hL hn j then (actualOldNativeCellResolventFourier432 W L hW hL ξ p (actualOldNativeCompressionCellIndex432 L hL i) (actualOldNativeCompressionCellIndex432 L hL j)*actualOldNativeCutReadPhase432 cut (actualRouteReads x route)) • actualOldNativeAdjointBlock432 (signedTransport (U z) x route) else 0) c d)
  by_cases h:endSigned x route=actualOldNativeCompressionFineSite432 L hL hn j
  · simp only [if_pos h,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualOldNativeAdjointPathEntryMeasurable432 U hU x route c d)
  · simp only [if_neg h]
    exact measurable_const
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothColumnCoeffMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProjectionCoeffMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandCappedEntryMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandProjectionCoeffMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectorCoeffMeasurable432
