import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeSelectedPhysicalFloorFromGatedActiveCenters432
import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldNativePhysicalRowReadSupport432
import ActualOldBareHistoryDefinitionCore432
import ActualOldRegisteredOrdinaryInputCoreUnified432

/-! Native literal formula of the original old copied-field all-channel
affine producer. Same old corrected history, same registeredOrdinaryInput,
same Ubar, one weight √(1/384), actual physical signed column pull, original
right-trivial DQ, original pulled offset and frozen coordinate fold.
The signed geometry per h is an explicit original registration input.
The exact old Paper source-coimport/reindex remains separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "D"=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local instance : DecidableEq Col:=Classical.decEq _
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen

local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
set_option maxHeartbeats 3000000 in
theorem actualOldNativeAllChannelCanonicalIdentityFloorActiveCenters432
    (B:ℕ)(hTreeCap:4*(step.L-1)≤B)
    (hDcap:∀e,actualOldRecordTreePatchRadius432 (D e)≤B)(hPeriod:2*B+1<N.val)
    (g:Col→Site N.val→SU2)(εf εn:ℝ)(hcd:0<cd)(hκ:0<κ)(hef:0≤εf)(hen:0≤εn)
    (hFitf:Real.sqrt (1/384:ℝ)*Real.sqrt cd*(16*εf)≤actualOldNativeUniformFloorDelta432 step.L B cd κ)
    (hFitn:Real.sqrt (1/384:ℝ)*Real.sqrt κ*εn≤actualOldNativeUniformFloorDelta432 step.L B cd κ)
    (hFineWeak:∀i∈(Win).active,∀f c,(idH,.inl (f,0,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D idH i.1→
      ∀l∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),
      ‖fundamental (actualOldJetGaugeField432 (g i) Ubar l)-1‖≤εf ∧
      ‖fundamental ((actualOldJetGaugeField432 (g i) Ubar l)⁻¹)-1‖≤εf)
    (hGauge:∀i∈(Win).active,∀e c,(idH,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D idH i.1→
      ∀q∈actualOldNativeSelectedPhysicalColPatch432 step.hL hNM D i,q∈(Win).active→
      ∀k:Fin 3,actualOldDirectReferenceDQValue432 N Ubar (D e) k q=
        ∑d:Fin 3,adjColor ((g i (D e).rootL)⁻¹) k d*
          actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) Ubar)
            (actualOldProtectedRecordGauge432 N (g i) (D e))
            (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d)
    (hNoiseWeak:∀i∈(Win).active,∀e c,(idH,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D idH i.1→
      ∀q∈actualOldNativeSelectedPhysicalColPatch432 step.hL hNM D i,q∈(Win).active→
      ∑d:Fin 3,(
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) Ubar)
          (actualOldProtectedRecordGauge432 N (g i) (D e))
          (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d-
        actualFirstRecordRootedBondLinear432 (D e)
          (fun e=>actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q) (e,d)))^2≤εn^2):
    (fullSelectedGram Win A-actualOldNativeUniformFloorLambda432 step.L B cd κ•(1:Matrix Col Col ℝ)).PosSemidef:=by

  let A0:Rows Col (ActualOldIdentityInputRow432 N M H):=A
  let D0:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J:=D
  let sf0:RegisteredFace N.val→Bool:=sf idH
  let sb0:Link M.val→Bool:=sb idH
  change (fullSelectedGram Win A0-actualOldNativeUniformFloorLambda432 step.L B cd κ•(1:Matrix Col Col ℝ)).PosSemidef
  have hFR:∀f c q,A0.L (idH,.inl (f,0,c)) q=if sf0 f then Real.sqrt (1/384:ℝ)*Real.sqrt cd*
      actualNativeCurvatureJet Ubar f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c else 0:=by
    exact actualOldNativeAllChannelCanonicalFineGated432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
  have hNR:∀e c q,A0.L (idH,.inr (e,c)) q=if sb0 e then (-Real.sqrt (1/384:ℝ)*Real.sqrt κ)*
      actualOldDirectReferenceDQValue432 N Ubar (D0 e) c q else 0:=by
    exact actualOldNativeAllChannelCanonicalNoiseGated432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
  have hFS:∀f q,q∈(Win).active→q.1∈actualOldOrdinaryFacePotential432 f→sf0 f=true:=by
    exact actualOldNativeAffineSelectedFineIdentityActive432 (step:=step) sites r tree cut
  have hNS:∀e q,q∈(Win).active→q.1∈actualFirstProtectedCompleteMidReads432 (D0 e).rootL (D0 e).rootR
      (D0 e).lift step.L step.J (D0 e).axis→sb0 e=true:=by
    exact actualOldNativeAffineSelectedNoiseIdentityActive432 (hNM:=hNM) T V sites r tree
  exact actualOldNativeSelectedPhysicalFloorFromGatedActiveCenters432 (Seed:=Seed) N M step.L sites r tree step.hL hNM tag rfl
    D0 (fun _=>rfl) (fun _=>rfl) B hTreeCap hDcap hPeriod idH g A0 Ubar cd κ εf εn hcd hκ hef hen hFitf hFitn
    sf0 sb0 hFS hNS hFR hNR hFineWeak hGauge hNoiseWeak
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalIdentityFloorActiveCenters432
