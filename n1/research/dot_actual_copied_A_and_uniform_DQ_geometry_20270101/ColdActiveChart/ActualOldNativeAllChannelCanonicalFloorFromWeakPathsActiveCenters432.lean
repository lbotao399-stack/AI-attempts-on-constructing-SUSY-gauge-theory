import ActualOldNativeAllChannelCanonicalIdentityFloorActiveCenters432
import ActualOldNativeAllChannelCopiedIdentityWeakGaugeLiftCap432
import ActualOldNativeSelectedFloorWeakTolerances432

/-! Full concrete native canonical copied A lower Gram floor from one
before-period local weak chord threshold. Literal generated selections and
frozen rows internally supplied; actual identity DQ gauge and three-color
flat comparison paid by same pair/root/tagged-line bank; no hGauge,
hNoiseWeak, hFineWeak, raw mask or perturbation callback. The genuine local
copied-field weak gauge witness remains a physical premise. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeAdjointPathLipschitz851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (row:ActualOrdinaryRowConstants)
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ
variable (P:ℕ)
local notation "B"=>5*step.L+12*P

/-- Canonical floor from actual local read weak-field bounds, with P, row
constants, actual fixed roster data and thresholds chosen before N,M. -/
theorem actualOldNativeAllChannelCanonicalFloorFromWeakPathsActiveCenters432(r0:I)
    (mem:ActualFirstVariableOffsetChoice step.L step.J→I)
    (δF δQ:ℝ)(hcd:0<cd)(hκ:0<κ)
    (hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hQs:δQ≤1):
    ∃α0:ℝ,0<α0∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)),
      (T idH).r0=r0→(T idH).member=mem→
      (∀i k,|(T idH).lift i k|≤(P:ℤ))→2*B+1<N.val→
      ∀(TagA TagB Seed:Type)[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB][Fintype Seed],
      ∀(axialDecode:Site M.val→TagA→I×FrameOrder)
      (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
      (Cn:ℝ)(V:Config M.val)(a:Site M.val→TagA)(β:Link M.val→TagB)
      (steps:List ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(cut:ℕ)
      (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
      (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
      (g:ActualOldOrdinaryNativeCol432 N→Site N.val→SU2)(α:ℝ),
      0≤α→α≤α0→
      (∀e d,member e (decode e d)=(T idH).member d)→
      let Ubar:=centeredReplica (n:=N.val) step.L V
      let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
      let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
      let Win:=actualOldOrdinaryNativeWindows432 N M step.L sites r tree
      (∀i∈Win.active,∀f c,(idH,.inl (f,0,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D idH i.1→
        ∀l∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),
        chord (actualOldLocalGaugeField432 (g i) Ubar l)≤α)→
      (∀i∈Win.active,∀e c,(idH,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D idH i.1→
        ∀y,(y=e.1∨y=advance e.1 e.2)→∀j k o,∀f∈actualRouteReads
          (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute ((T idH).lift j)))
          (actualOrderedLiftRoute o ((T idH).lift k-(T idH).lift j)),
          chord (actualOldLocalGaugeField432 (g i) Ubar f)≤α)→
      (∀i∈Win.active,∀e c,(idH,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D idH i.1→
        ∀y,(y=e.1∨y=advance e.1 e.2)→∀j o,∀f∈actualRouteReads
          (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o ((T idH).lift j)),
          chord (actualOldLocalGaugeField432 (g i) Ubar f)≤α)→
      (∀i∈Win.active,∀e c,(idH,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D idH i.1→
        ∀j:TagB,∀f∈actualRouteReads
          (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute ((T idH).lift (member e j))))
          (List.replicate step.L (.inl e.2)),
          chord (actualOldLocalGaugeField432 (g i) Ubar f)≤α)→
      let A:=actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hQs steps row v cut sites r tag UF dchart cfrozen χfrozen
      (fullSelectedGram Win A-actualOldNativeUniformFloorLambda432 step.L B cd κ•
        (1:Matrix (ActualOldOrdinaryNativeCol432 N) (ActualOldOrdinaryNativeCol432 N) ℝ)).PosSemidef:=by
  classical
  let εf:=actualOldNativeSelectedFloorFineTol432 step.L B cd κ
  let εn:=actualOldNativeSelectedFloorNoiseTol432 step.L B cd κ
  have htol:=actualOldNativeSelectedFloorWeakTolerances432 step.L B cd κ hcd hκ
  obtain ⟨αn,hαn,hnprop⟩:=actualOldNativeAllChannelCopiedIdentityWeakGaugeLiftCap432
    (step:=step) r0 mem P εn δF δQ htol.2.1 hF hFs hQ hQs
  refine ⟨min αn εf,lt_min hαn htol.1,?_⟩
  intro N M ninst minst hNM T hr hm hLift hPeriod TagA TagB Seed ia na ib nb iS axialDecode member decode Cn V a β steps v cut sites r tag UF dchart cfrozen χfrozen g α hα ha hmem
  dsimp only
  intro hFineRead hPRead hRRead hSRead
  let Ubar:=centeredReplica (n:=N.val) step.L V
  let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
  let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
  let Win:=actualOldOrdinaryNativeWindows432 N M step.L sites r tree
  have hDcap:∀e,actualOldRecordTreePatchRadius432 (D e)≤B:=by
    intro e
    have hh:=actualOldNativeSharedLiftStageRadius432 N M step.L step.J
      (actualOldNativeAffineChosenTable432 (hNM:=hNM) T V idH) P hLift
    rw [←actualOldSharedSiteRecordRadiusEq432 N M step.L step.J
      (actualOldNativeAffineChosenTable432 (hNM:=hNM) T V idH) step.hL hNM e] at hh
    exact hh
  have hFineWeak:∀i∈Win.active,∀f c,(idH,.inl (f,0,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D idH i.1→
      ∀l∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),
      ‖fundamental (actualOldJetGaugeField432 (g i) Ubar l)-1‖≤εf ∧
      ‖fundamental ((actualOldJetGaugeField432 (g i) Ubar l)⁻¹)-1‖≤εf:=by
    intro i ia f c hi l hl
    have hw:chord (actualOldJetGaugeField432 (g i) Ubar l)≤εf:=
      (hFineRead i ia f c hi l hl).trans (ha.trans (min_le_right _ _))
    constructor
    · rw [norm_sub_rev,fundamentalChordNorm]
      exact hw
    · rw [norm_sub_rev,fundamentalChordNorm,chordInv]
      exact hw
  have hN:∀i∈Win.active,∀e c,(idH,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D idH i.1→
      ∀q:ActualOldDirectCol432 N,
      (∀k:Fin 3,actualOldDirectReferenceDQValue432 N Ubar (D e) k q=
        ∑d:Fin 3,adjColor (((g i) (D e).rootL)⁻¹) k d*
          actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) Ubar)
            (actualOldProtectedRecordGauge432 N (g i) (D e))
            (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d)∧
      ∑d:Fin 3,(
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) Ubar)
          (actualOldProtectedRecordGauge432 N (g i) (D e))
          (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d-
        actualFirstRecordRootedBondLinear432 (D e)
          (fun f=>actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q) (f,d)))^2≤εn^2:=by
    intro i ia e c hi q
    exact hnprop N M hNM T hr hm TagA TagB axialDecode member decode Cn V q (g i) a β e α
      hα (ha.trans (min_le_left _ _)) (hmem e) hLift (hPRead i ia e c hi) (hRRead i ia e c hi) (hSRead i ia e c hi)
  have hFloor:=actualOldNativeAllChannelCanonicalIdentityFloorActiveCenters432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hQs
    steps row v cut sites r tag UF dchart cfrozen χfrozen B (by omega) hDcap hPeriod g εf εn hcd hκ htol.1.le htol.2.1.le
    htol.2.2.1 htol.2.2.2 hFineWeak
    (fun i ia e c hi q _ _=> (hN i ia e c hi q).1)
    (fun i ia e c hi q _ _=> (hN i ia e c hi q).2)
  convert hFloor using 1
  congr 1
  all_goals
    ext i j
    simp [fullSelectedGram,Windows.coeff,Matrix.one_apply]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalFloorFromWeakPathsActiveCenters432
