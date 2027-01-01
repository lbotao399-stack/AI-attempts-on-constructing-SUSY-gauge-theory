import ActualOldNativeAllChannelCanonicalFloorFromWeakPathsActiveCenters432
import ActualOldNativeIdentityPatchFineWeakRadius432
import ActualOldNativeActiveNoiseRowWeakBall432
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
open XuGap.ActualReplicaParent851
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

theorem actualOldNativeAllChannelCanonicalFloorFromWeakBallUniform432
    (δF δQ:ℝ)(hcd:0<cd)(hκ:0<κ)
    (hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hQs:δQ≤1):
    ∃α0:ℝ,0<α0∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)),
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
      (∀i∈Win.active,∀l∈actualOldFineParentWeakSet432 (N:=N) step.L
        (nativeCenteredParent (m:=M.val) step.L i.1.1) (60*B+20),
        chord (actualOldLocalGaugeField432 (g i) Ubar l)≤α)→
      let A:=actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hQs steps row v cut sites r tag UF dchart cfrozen χfrozen
      (fullSelectedGram Win A-actualOldNativeUniformFloorLambda432 step.L B cd κ•
        (1:Matrix (ActualOldOrdinaryNativeCol432 N) (ActualOldOrdinaryNativeCol432 N) ℝ)).PosSemidef :=by
  classical
  let S:=I×(ActualFirstVariableOffsetChoice step.L step.J→I)
  let rr:S→ℝ:=fun s=>Classical.choose (actualOldNativeAllChannelCanonicalFloorFromWeakPathsActiveCenters432
    (step:=step) row P s.1 s.2 δF δQ hcd hκ hF hFs hQ hQs)
  have hp:∀s:S,0<rr s:=fun s=>(Classical.choose_spec (actualOldNativeAllChannelCanonicalFloorFromWeakPathsActiveCenters432
    (step:=step) row P s.1 s.2 δF δQ hcd hκ hF hFs hQ hQs)).1
  let α0:=Finset.univ.inf' (Finset.univ_nonempty (α:=S)) rr
  have hα0:0<α0:=(Finset.lt_inf'_iff _).2 (fun s _=>hp s)
  refine ⟨α0,hα0,?_⟩
  intro N M ninst minst hNM T hLift hPeriod TagA TagB Seed ia na ib nb iS axialDecode member decode Cn V a β steps v cut sites r tag UF dchart cfrozen χfrozen g α hα ha hmem
  dsimp only
  intro hBall
  let s:S:=((T idH).r0,(T idH).member)
  have hle:α0≤rr s:=Finset.inf'_le rr (Finset.mem_univ s)
  have hprop:=(Classical.choose_spec (actualOldNativeAllChannelCanonicalFloorFromWeakPathsActiveCenters432
    (step:=step) row P s.1 s.2 δF δQ hcd hκ hF hFs hQ hQs)).2
  let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
  have hDcap:∀e,actualOldRecordTreePatchRadius432 (D e)≤B:=by
    intro e
    have hh:=actualOldNativeSharedLiftStageRadius432 N M step.L step.J
      (actualOldNativeAffineChosenTable432 (hNM:=hNM) T V idH) P hLift
    rw [←actualOldSharedSiteRecordRadiusEq432 N M step.L step.J
      (actualOldNativeAffineChosenTable432 (hNM:=hNM) T V idH) step.hL hNM e] at hh
    exact hh
  apply hprop N M hNM T rfl rfl hLift hPeriod TagA TagB Seed axialDecode member decode Cn V a β steps v cut sites r tag UF dchart cfrozen χfrozen g α hα (ha.trans hle) hmem
  · intro i ia f c hi l hl
    apply hBall i ia l
    have hrad:=actualOldNativeIdentityPatchFineWeakRadius432 step.hL hNM D (fun _=>rfl)
      B (by omega) hDcap i f c hi l hl
    simp only [actualOldFineParentWeakSet432,Finset.mem_filter,Finset.mem_univ,true_and]
    have hc : (XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (nativeCenteredParent (m:=M.val) step.L i.1.1) (nativeCenteredParent (m:=M.val) step.L l.1):ℝ)≤(48*((5*step.L+12*P:ℕ):ℝ)+16:ℝ):=hrad
    have hn : XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (nativeCenteredParent (m:=M.val) step.L i.1.1) (nativeCenteredParent (m:=M.val) step.L l.1)≤48*B+16:=by exact_mod_cast hc
    omega
  · intro i ia e c hi y hy j k o f hf
    exact hBall i ia f ((actualOldNativeActiveNoiseRowWeakBall432 (hNM:=hNM) (T idH) D idH i e c hi P hLift member).1 y hy j k o f hf)
  · intro i ia e c hi y hy j o f hf
    exact hBall i ia f ((actualOldNativeActiveNoiseRowWeakBall432 (hNM:=hNM) (T idH) D idH i e c hi P hLift member).2.1 y hy j o f hf)
  · intro i ia e c hi j f hf
    exact hBall i ia f ((actualOldNativeActiveNoiseRowWeakBall432 (hNM:=hNM) (T idH) D idH i e c hi P hLift member).2.2 j f hf)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalFloorFromWeakBallUniform432
