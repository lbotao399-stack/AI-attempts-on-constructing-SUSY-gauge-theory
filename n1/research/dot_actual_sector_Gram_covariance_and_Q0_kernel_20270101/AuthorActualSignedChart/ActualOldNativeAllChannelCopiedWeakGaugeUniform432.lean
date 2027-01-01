import ActualOldNativeAllChannelCopiedIdentityGauge432
import ActualOldNativeSameBorelSelectedDQWeakUniformRoster432
import ActualOldNativeRawWeakGaugeSelectedMask432
import ActualOldNativeSharedLiftWeakPathCap432
import ActualOldSelectedDQWeakScalarThreshold432

/-! One genuine local weak chart on the actual copied Ubar supplies BOTH
selected all-channel DQ gauge and quantitative three-color flat comparison.
Original raw success is derived from the actual pair/root/tagged connector
reads. No separate determinant, normalization, log or gauge callback.
Uniform positive radius before all periods and all actual finite root/member choices. -/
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

theorem actualOldNativeAllChannelCopiedWeakGaugeUniform432(P:ℕ)(ε δF δQ:ℝ)
    (hε:0<ε)(hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hQs:δQ≤1):
    ∃α0:ℝ,0<α0∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)),
      ∀h:H,
      ∀(TagA TagB:Type)[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB],
      ∀(axialDecode:Site M.val→TagA→I×FrameOrder)
      (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
      (Cn:ℝ)(V:Config M.val)(q:ActualOldDirectCol432 N)(g:Site N.val→SU2)
      (a:Site M.val→TagA)(β:Link M.val→TagB)(e:Link M.val)(α:ℝ),
      0≤α→α≤α0→
      (∀d,member e (decode e d)=(T h).member d)→
      (∀i k,|(T h).lift i k|≤(P:ℤ))→
      (∀y, (y=e.1∨y=advance e.1 e.2)→∀i j o,∀f∈actualRouteReads
        (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute ((T h).lift i)))
        (actualOrderedLiftRoute o ((T h).lift j-(T h).lift i)),
        chord (actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) f)≤α)→
      (∀y, (y=e.1∨y=advance e.1 e.2)→∀i o,∀f∈actualRouteReads
        (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o ((T h).lift i)),
         chord (actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) f)≤α)→
      (∀j:TagB,∀f∈actualRouteReads
        (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute ((T h).lift (member e j))))
        (List.replicate step.L (.inl e.2)),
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
  classical
  let K:=step.L+8*P
  obtain ⟨δ,hδ,hprop⟩:=actualOldNativeSameBorelSelectedDQWeakUniformRoster432 (step:=step) (I:=I) K ε hε
  obtain ⟨α0,hα0,hscalar⟩:=actualOldSelectedDQWeakScalarThreshold432 K δ δF δQ hδ hF hQ
  refine ⟨α0,hα0,?_⟩
  intro N M ninst minst hNM T h TagA TagB ia na ib nb axialDecode member decode Cn V q g a β e α hα ha hmem hLift hP hR hTagged
  obtain ⟨h1,h2,hsmall,hlog,hRsmall,hFpass,hQpass⟩:=hscalar α hα ha
  obtain ⟨hLK,hPair,hRoot⟩:=actualOldNativeSharedLiftWeakPathCap432 (T h) P hLift
  let Ubar:=actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
  let G:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
  have hPR:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      (G.site y i) (G.pairPath y i j o),chord (actualOldLocalGaugeField432 g Ubar f)≤α:=by
    intro y hy
    exact hP y (by simpa using hy)
  have hRR:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      (G.site y (G.root y)) (G.rootPath y i o),chord (actualOldLocalGaugeField432 g Ubar f)≤α:=by
    intro y hy i o
    rw [show G.site y (G.root y)=fineCenter step.L step.hL hNM y from
      actualOldNativeSharedRawRootRead432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn y]
    exact hR y (by simpa using hy) i o
  have hMask:=actualOldNativeRawWeakGaugeSelectedMask432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
    g Ubar a hQs e K α hα hRsmall hFpass hQpass hF.le hFs hLK
    (fun _ _=>hPair) (fun _ _=>hRoot) hPR hRR hTagged
  have hLine:∀d,∀f∈actualRouteReads (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (actualFirstVariableOffset step.L step.J d))) (List.replicate step.L (.inl e.2)),
      chord (actualOldLocalGaugeField432 g Ubar f)≤α:=by
    intro d f hf
    apply hTagged (decode e d) f
    rw [hmem d,(T h).memberLift d]
    exact hf
  have hw:=hprop N M hNM (T h) TagA TagB axialDecode member decode δF δQ Cn
    Ubar q g a β e α hF.le hFs hQs hα h1 h2 hsmall hlog hLK hMask hmem hPair hRoot hP hR hLine
  dsimp only
  refine ⟨hMask,?_,?_⟩
  · intro c
    exact actualOldNativeSameBorelSelectedDQGauge432 (hNM:=hNM) (T h) axialDecode member decode
      δF δQ Cn Ubar q g a β hQs e c hF.le hFs hMask.1 hMask.2.1 hMask.2.2 hmem
  · exact hw
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCopiedWeakGaugeUniform432
