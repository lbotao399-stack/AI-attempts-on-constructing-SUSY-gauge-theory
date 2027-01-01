import ActualOldNativeAllChannelCopiedIdentityGauge432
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

theorem actualOldNativeAllChannelCopiedIdentityWeakGauge432(r0:I)
    (mem:ActualFirstVariableOffsetChoice step.L step.J→I)(K:ℕ)(ε:ℝ)(hε:0<ε):
    ∃δ:ℝ,0<δ∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)),
      (T idH).r0=r0→(T idH).member=mem→
      ∀(TagA TagB:Type)[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB],
      ∀(axialDecode:Site M.val→TagA→I×FrameOrder)
      (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
      (δF δQ Cn:ℝ)(V:Config M.val)(q:ActualOldDirectCol432 N)(g:Site N.val→SU2)
      (a:Site M.val→TagA)(β:Link M.val→TagB)(e:Link M.val)(α:ℝ),
      0≤δF→δF≤actualOldNativeRawBorelUniformThreshold432→δQ≤1→0≤α→
      3*(K:ℝ)*α<δ→(3*(K:ℝ))^2*α<δ→3*(K:ℝ)*α≤actualOldNativeUniformDeltaF432→
      3*actualOldNativeUniformLogBound432 (3*(K:ℝ)*α)<δ→step.L≤K→
      25*(K:ℝ)*α<1→3*(K:ℝ)*α<δF→(25*(K:ℝ)*α)^2/2<δQ→
      (∀d,member e (decode e d)=(T idH).member d)→
      (∀i j o,(actualOrderedLiftRoute o ((T idH).lift j-(T idH).lift i)).length≤K)→
      (∀i o,(actualOrderedLiftRoute o ((T idH).lift i)).length≤K)→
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
        actualFirstRecordRootedBondLinear432 D (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c)))^2≤ε^2:=by
  classical
  obtain ⟨δ,hδ,hprop⟩:=actualOldNativeSameBorelSelectedDQWeak432 (step:=step) r0 mem K ε hε
  refine ⟨δ,hδ,?_⟩
  intro N M ninst minst hNM T hr hm TagA TagB ia na ib nb axialDecode member decode δF δQ Cn V q g a β e α hF hFsmall hQ hα h1 h2 hsmall hlog hLK hRsmall hFpass hQpass hmem hPair hRoot hP hR hTagged
  let Ubar:=centeredReplica (n:=N.val) step.L V
  let G:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
  have hPR:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      (G.site y i) (G.pairPath y i j o),chord (actualOldLocalGaugeField432 g Ubar f)≤α:=by
    intro y hy
    exact hP y (by simpa using hy)
  have hRR:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      (G.site y (G.root y)) (G.rootPath y i o),chord (actualOldLocalGaugeField432 g Ubar f)≤α:=by
    intro y hy i o
    rw [show G.site y (G.root y)=fineCenter step.L step.hL hNM y from
      actualOldNativeSharedRawRootRead432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn y]
    exact hR y (by simpa using hy) i o
  have hMask:=actualOldNativeRawWeakGaugeSelectedMask432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
    g Ubar a hQ e K α hα hRsmall hFpass hQpass hF hFsmall hLK
    (fun _ _=>hPair) (fun _ _=>hRoot) hPR hRR hTagged
  have hLine:∀d,∀f∈actualRouteReads (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (actualFirstVariableOffset step.L step.J d))) (List.replicate step.L (.inl e.2)),
      chord (actualOldLocalGaugeField432 g Ubar f)≤α:=by
    intro d f hf
    apply hTagged (decode e d) f
    rw [hmem d,(T idH).memberLift d]
    exact hf
  have hw:=hprop N M hNM (T idH) hr hm TagA TagB axialDecode member decode δF δQ Cn
    Ubar q g a β e α hF hFsmall hQ hα h1 h2 hsmall hlog hLK hMask hmem hPair hRoot hP hR hLine
  dsimp only
  refine ⟨?_,?_⟩
  · intro c
    exact actualOldNativeAllChannelCopiedIdentityGauge432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hQ q g e c hF hFsmall hMask.1 hMask.2.1 hMask.2.2 hmem
  · rw [actualOldNativeAllChannelChosenBondIdentity432 (hNM:=hNM) T V e]
    exact hw
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCopiedIdentityWeakGauge432
