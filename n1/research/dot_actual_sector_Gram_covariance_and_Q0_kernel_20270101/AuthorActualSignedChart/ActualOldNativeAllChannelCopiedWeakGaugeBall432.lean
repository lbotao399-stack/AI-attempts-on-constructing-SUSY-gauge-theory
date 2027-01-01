import ActualOldNativeAllChannelCopiedWeakGaugeUniform432
import ActualOldNativeAnyNoiseBondWeakBall432

/-! One genuine local weak chart on the actual copied Ubar supplies BOTH
selected all-channel DQ gauge and quantitative three-color flat comparison.
Original raw success is derived from the actual pair/root/tagged connector
reads. No separate determinant, normalization, log or gauge callback.
Uniform positive radius before all periods and all actual finite root/member choices. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩

theorem actualOldNativeAllChannelCopiedWeakGaugeBall432(P:ℕ)(ε δF δQ:ℝ)
    (hε:0<ε)(hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hQs:δQ≤1):
    ∃α0:ℝ,0<α0∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)),
      ∀h:H,
      ∀(TagA TagB:Type)[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB],
      ∀(axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
      (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
      (Cn:ℝ)(V:Config M.val)(q:ActualOldDirectCol432 N)(g:XuGap.ActualFiniteSU2OverlapU01.Site N.val→SU2)
      (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(β:Link M.val→TagB)(e:Link M.val)(α:ℝ),
      0≤α→α≤α0→
      (∀d,member e (decode e d)=(T h).member d)→
      (∀i k,|(T h).lift i k|≤(P:ℤ))→
      (∀f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite e.1)
        (60*(5*step.L+12*P)+20),
        chord (actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) f)≤α)→
      let Ubar:=actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
      let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e
      (let G:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
       rawSiteOK432 G Ubar e.1∧rawSiteOK432 G Ubar (advance e.1 e.2)∧rawBondOK432 G Ubar a e)∧
      (∀c:Fin 3,actualOldDirectReferenceDQValue432 N Ubar D c q=
        ∑d:Fin 3,adjColor ((g D.rootL)⁻¹) c d*
          actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g Ubar)
            (actualOldProtectedRecordGauge432 N g D)
            (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d)∧
      ∑c:Fin 3,(actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g Ubar)
        (actualOldProtectedRecordGauge432 N g D) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) c-
        actualFirstRecordRootedBondLinear432 D (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c)))^2≤ε^2:=by
  obtain ⟨α0,hα0,hprop⟩:=actualOldNativeAllChannelCopiedWeakGaugeUniform432 (step:=step) (I:=I) P ε δF δQ hε hF hFs hQ hQs
  refine ⟨α0,hα0,?_⟩
  intro N M ninst minst hNM T h TagA TagB ia na ib nb axialDecode member decode Cn V q g a β e α hα ha hmem hLift hBall
  obtain ⟨hP,hR,hTagged⟩:=actualOldNativeAnyNoiseBondWeakBall432 (hNM:=hNM) (T h) e P hLift member
  exact hprop N M hNM T h TagA TagB axialDecode member decode Cn V q g a β e α hα ha hmem hLift
    (fun y hy i j o f hf=>hBall f (hP y hy i j o f hf))
    (fun y hy i o f hf=>hBall f (hR y hy i o f hf))
    (fun j f hf=>hBall f (hTagged j f hf))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCopiedWeakGaugeBall432
