import ActualOldNativeSelectedFloorCanonicalMask432
import ActualOldNativeSelectedFloorUniformPhysicalActiveCenters432
import ActualOldNativeSelectedRowPatchDeltaActiveCenters432
import ActualOldNativeSelectedNoiseNumericDeltaRebound432
import ActualOldNativePhysicalRowReadSupport432

/-! Original full selected Gram floor from the actual selected, copied identity-history
fine curvature and protected noise coefficient formulas, on the same
canonical raw forest. Structural support is now derived internally from
the literal physical reads. The genuine local gauge weak-field estimate
and exact protected DQ-to-flat difference are the remaining analytic
conditions, with a numerical tolerance chosen before the period. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][Fintype H][DecidableEq H]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RT"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq Col:=Classical.decEq _
local instance : DecidableEq RT:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

set_option maxHeartbeats 3000000 in
theorem actualOldNativeSelectedPhysicalFloorFromGatedActiveCenters432
    (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (hTree:tree=actualOldNativeRawLocalTreeMask432 L hL hNM tag)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:∀b,(D b).rootL=fineCenter L hL hNM b.1)
    (hRootR:∀b,(D b).rootR=fineCenter L hL hNM (advance b.1 b.2))
    (B:ℕ)(hTreeCap:4*(L-1)≤B)(hDcap:∀b,actualOldRecordTreePatchRadius432 (D b)≤B)
    (hPeriod:2*B+1<N.val)
    (h0:H)(g:Col→Site N.val→SU2)(A:Rows Col RT)(U:Config N.val)
    (cd κ εf εn:ℝ)(hcd:0<cd)(hκ:0<κ)(hef:0≤εf)(hen:0≤εn)
    (hFitf:Real.sqrt (1/384:ℝ)*Real.sqrt cd*(16*εf)≤actualOldNativeUniformFloorDelta432 L B cd κ)
    (hFitn:Real.sqrt (1/384:ℝ)*Real.sqrt κ*εn≤actualOldNativeUniformFloorDelta432 L B cd κ)
    (sf:RegisteredFace N.val→Bool)(sb:Link M.val→Bool)
    (hFineSelect:∀f q,q∈(Win).active→q.1∈actualOldOrdinaryFacePotential432 f→sf f=true)
    (hNoiseSelect:∀b q,q∈(Win).active→q.1∈actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis→sb b=true)
    (hFineReg:∀f:RegisteredFace N.val,∀c:Fin 3,∀q:Col,
      A.L (h0,.inl (f,0,c)) q=if sf f then Real.sqrt (1/384:ℝ)*Real.sqrt cd*
        actualNativeCurvatureJet U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c else 0)
    (hNoiseReg:∀b:Link M.val,∀c:Fin 3,∀q:Col,
      A.L (h0,.inr (b,c)) q=if sb b then (-Real.sqrt (1/384:ℝ)*Real.sqrt κ)*actualOldDirectReferenceDQValue432 N U (D b) c q else 0)
    (hFineWeak:∀i∈(Win).active,∀f c,(h0,.inl (f,0,c))∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→
      ∀l∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),
      ‖fundamental (actualOldJetGaugeField432 (g i) U l)-1‖≤εf ∧
      ‖fundamental ((actualOldJetGaugeField432 (g i) U l)⁻¹)-1‖≤εf)
    (hGauge:∀i∈(Win).active,∀b c,(h0,.inr (b,c))∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→
      ∀q∈actualOldNativeSelectedPhysicalColPatch432 hL hNM D i,q∈(Win).active→
      ∀k:Fin 3,actualOldDirectReferenceDQValue432 N U (D b) k q=
        ∑d:Fin 3,adjColor ((g i (D b).rootL)⁻¹) k d*
          actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) U)
            (actualOldProtectedRecordGauge432 N (g i) (D b))
            (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d)
    (hNoiseWeak:∀i∈(Win).active,∀b c,(h0,.inr (b,c))∈actualOldNativeAllColorRowPatch432 hL hNM D h0 i.1→
      ∀q∈actualOldNativeSelectedPhysicalColPatch432 hL hNM D i,q∈(Win).active→
      ∑d:Fin 3,(
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) U)
          (actualOldProtectedRecordGauge432 N (g i) (D b))
          (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d-
        actualFirstRecordRootedBondLinear432 (D b)
          (fun e=>actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q) (e,d)))^2≤εn^2):
    (fullSelectedGram Win A-actualOldNativeUniformFloorLambda432 L B cd κ•(1:Matrix Col Col ℝ)).PosSemidef:=by
  have hδ:0<actualOldNativeUniformFloorDelta432 L B cd κ:=(actualOldNativeSelectedFloorUniformConstants432 L B cd κ hcd hκ).2.2.1
  have hf:∀f:RegisteredFace N.val,∀c:Fin 3,∀q:Col,
      q.1∉actualOldOrdinaryFacePotential432 f→A.L (h0,.inl (f,0,c)) q=0:=by
    intro f c q hq
    rw [hFineReg,actualOldNativeFinePhysicalReadOutside432 N U f q c hq,mul_zero]
    simp
  have hn:∀b:Link M.val,∀c:Fin 3,∀q:Col,
      q.1∉actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis→
      A.L (h0,.inr (b,c)) q=0:=by
    intro b c q hq
    rw [hNoiseReg,actualOldDirectDQCompleteReadOutside432 N U (D b) q c hq,mul_zero]
    simp
  have hfLive:∀f c q,q∈(Win).active→
      A.L (h0,.inl (f,0,c)) q=Real.sqrt (1/384:ℝ)*Real.sqrt cd*
        actualNativeCurvatureJet U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c:=by
    intro f c q ha
    by_cases hq:q.1∈actualOldOrdinaryFacePotential432 f
    · rw [hFineReg,if_pos (hFineSelect f q ha hq)]
    · rw [hf f c q hq,actualOldNativeFinePhysicalReadOutside432 N U f q c hq,mul_zero]
  have hnLive:∀b c q,q∈(Win).active→
      A.L (h0,.inr (b,c)) q=(-Real.sqrt (1/384:ℝ)*Real.sqrt κ)*actualOldDirectReferenceDQValue432 N U (D b) c q:=by
    intro b c q ha
    by_cases hq:q.1∈actualFirstProtectedCompleteMidReads432 (D b).rootL (D b).rootR (D b).lift L J (D b).axis
    · rw [hNoiseReg,if_pos (hNoiseSelect b q ha hq)]
    · rw [hn b c q hq,actualOldDirectDQCompleteReadOutside432 N U (D b) q c hq,mul_zero]
  have hout:=actualOldNativeOriginalRowPatchOutside432 N M L sites r tree hL hNM D h0 g A cd κ hf hn
  have hdiff:=actualOldNativeSelectedRowPatchDeltaActiveCenters432 N M L sites r tree hL hNM D h0 g A cd κ
    (actualOldNativeUniformFloorDelta432 L B cd κ) hδ.le hf hn
    (fun i ia f c hi q _ hq=>by
      rw [hfLive f c q hq]
      exact (actualOldNativeSelectedFineNumericDelta432 N M L sites r tree D h0 g U cd κ i f c q hq εf hef
        (hFineWeak i ia f c hi)).trans hFitf)
    (fun i ia b c hi q hq ha=>by
      rw [hnLive b c q ha]
      exact (actualOldNativeSelectedNoiseNumericDelta432 N M L sites r tree D h0 g U cd κ i b c q ha εn hen
        (hGauge i ia b c hi q hq ha) (hNoiseWeak i ia b c hi q hq ha)).trans hFitn)
  have ht:tree=actualOldPhysicalForestMask432 L hL hNM tag:=hTree.trans (actualOldNativePhysicalForestMaskCanonical432 L hL hNM tag).symm
  exact actualOldNativeSelectedFloorUniformPhysicalActiveCenters432 N M L sites r tree hL hNM tag ht D hRootL hRootR B hTreeCap hDcap
    hPeriod h0 g A cd κ hcd hκ hout hdiff
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedPhysicalFloorFromGatedActiveCenters432
