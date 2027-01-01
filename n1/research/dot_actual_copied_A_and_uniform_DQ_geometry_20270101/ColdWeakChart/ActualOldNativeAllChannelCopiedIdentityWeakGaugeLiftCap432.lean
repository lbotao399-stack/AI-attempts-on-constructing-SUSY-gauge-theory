import ActualOldNativeAllChannelCopiedIdentityWeakGauge432
import ActualOldNativeSharedLiftWeakPathCap432
import ActualOldSelectedDQWeakScalarThreshold432
import ActualOldNativeSameBorelSelectedDQWeakRebound432
import ActualOldNativeRawWeakGaugeSelectedMask432

/-! One genuine local weak chart on the actual copied Ubar supplies BOTH
selected identity DQ gauge and quantitative three-color flat comparison.
Original raw success is derived from the actual pair/root/tagged connector
reads. No separate determinant, normalization, log or gauge callback.
Threshold δ chosen before physical periods for fixed frame roster. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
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

theorem actualOldNativeAllChannelCopiedIdentityWeakGaugeLiftCap432(r0:I)
    (mem:ActualFirstVariableOffsetChoice step.L step.J→I)(P:ℕ)(ε δF δQ:ℝ)
    (hε:0<ε)(hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hQs:δQ≤1):
    ∃α0:ℝ,0<α0∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)),
      (T idH).r0=r0→(T idH).member=mem→
      ∀(TagA TagB:Type)[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB],
      ∀(axialDecode:Site M.val→TagA→I×FrameOrder)
      (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
      (Cn:ℝ)(V:Config M.val)(q:ActualOldDirectCol432 N)(g:Site N.val→SU2)
      (a:Site M.val→TagA)(β:Link M.val→TagB)(e:Link M.val)(α:ℝ),
      0≤α→α≤α0→
      (∀d,member e (decode e d)=(T idH).member d)→
      (∀i k,|(T idH).lift i k|≤(P:ℤ))→
      (∀y, (y=e.1∨y=advance e.1 e.2)→∀i j o,∀f∈actualRouteReads
        (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute ((T idH).lift i)))
        (actualOrderedLiftRoute o ((T idH).lift j-(T idH).lift i)),
        chord (actualOldLocalGaugeField432 g (centeredReplica (n:=N.val) step.L V) f)≤α)→
      (∀y, (y=e.1∨y=advance e.1 e.2)→∀i o,∀f∈actualRouteReads
        (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o ((T idH).lift i)),
         chord (actualOldLocalGaugeField432 g (centeredReplica (n:=N.val) step.L V) f)≤α)→
      (∀j:TagB,∀f∈actualRouteReads
        (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute ((T idH).lift (member e j))))
        (List.replicate step.L (.inl e.2)),
        chord (actualOldLocalGaugeField432 g (centeredReplica (n:=N.val) step.L V) f)≤α)→
      let Ubar:=centeredReplica (n:=N.val) step.L V
      let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH e
      (∀c:Fin 3,actualOldDirectReferenceDQValue432 N Ubar D c q=
        ∑d:Fin 3,adjColor ((g D.rootL)⁻¹) c d*
          actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g Ubar)
            (actualOldProtectedRecordGauge432 N g D)
            (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d)∧
      ∑c:Fin 3,(actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g Ubar)
        (actualOldProtectedRecordGauge432 N g D) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) c-
        actualFirstRecordRootedBondLinear432 D (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c)))^2≤ε^2 :=by
  let K:=step.L+8*P
  obtain ⟨δ,hδ,hprop⟩:=actualOldNativeAllChannelCopiedIdentityWeakGauge432 (step:=step) r0 mem K ε hε
  obtain ⟨α0,hα0,hscalar⟩:=actualOldSelectedDQWeakScalarThreshold432 K δ δF δQ hδ hF hQ
  refine ⟨α0,hα0,?_⟩
  intro N M ninst minst hNM T hr hm TagA TagB ia na ib nb axialDecode member decode Cn V q g a β e α hα ha hmem hLift hP hR hTagged
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=hscalar α hα ha
  have hcap:=actualOldNativeSharedLiftWeakPathCap432 (T idH) P hLift
  exact hprop N M hNM T hr hm TagA TagB axialDecode member decode δF δQ Cn V q g a β e α
    hF.le hFs hQs hα h1 h2 h3 h4 hcap.1 h5 h6 h7 hmem hcap.2.1 hcap.2.2 hP hR hTagged
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCopiedIdentityWeakGaugeLiftCap432
