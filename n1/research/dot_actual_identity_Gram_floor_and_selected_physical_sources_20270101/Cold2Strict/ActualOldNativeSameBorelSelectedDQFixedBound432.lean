import ActualOldNativeSameBorelPhysicalDQValue432
import ActualOldAmbientProtectedDQPhysical432
import ActualOldNativeRawPhysicalMeanEndpoints432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 2000000
noncomputable section
attribute [local instance] Classical.propDecidable
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (q:ActualOldDirectCol432 N)
local notation "b" => actualOldDirectFrameInput432 N q
local notation "Wt" => fun y:Site M.val=>actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)

local notation "Tsel" => actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T
local notation "D" => fun U e=>actualFirstSharedSiteBondRecord432 N M step.L step.J (Tsel U) step.hL hNM e
variable (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ<1)(e:Link M.val)(color:Fin 3)
include hδQ in
theorem actualOldNativeSameBorelSelectedDQFixedBound432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    ∃B:ℝ,0≤B∧∀U:Config N.val,
      |if rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e
      then actualOldDirectReferenceDQValue432 N U (D U e) color q else 0|≤B:=by
  classical
  let rL:=fineCenter step.L step.hL hNM e.1
  let rR:=fineCenter step.L step.hL hNM (advance e.1 e.2)
  let R:=actualOldNativeUniformLogBound432 δF
  let Bk:=actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T
  obtain ⟨K,hK⟩:=actualOldAmbientProtectedDQCompact432 rL rR T.lift (T.order e.1)
    (T.order (advance e.1 e.2)) T.r0 e.2 T.member b R (1-δQ) (by linarith) color
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro U
  by_cases hk:rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e
  · simp only [if_pos hk]
    have hL:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U e.1
      hδ hsmall hk.1 ((Bk e.1).h U) ((Bk e.1).c ((Bk e.1).h U)) ((Bk e.1).hmin U) ((Bk e.1).cmin ((Bk e.1).h U))
    have hR:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U (advance e.1 e.2)
      hδ hsmall hk.2.1 ((Bk (advance e.1 e.2)).h U) ((Bk (advance e.1 e.2)).c ((Bk (advance e.1 e.2)).h U))
      ((Bk (advance e.1 e.2)).hmin U) ((Bk (advance e.1 e.2)).cmin ((Bk (advance e.1 e.2)).h U))
    have hzL:‖(D U e).zL‖≤R:=by
      apply (pi_norm_le_iff_of_nonempty _).2
      intro p
      rw [Real.norm_eq_abs]
      exact hL.1 p
    have hzR:‖(D U e).zR‖≤R:=by
      apply (pi_norm_le_iff_of_nonempty _).2
      intro p
      rw [Real.norm_eq_abs]
      exact hR.1 p
    have hmL:=actualOldNativeChosenLogBasedMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U e.1
      hδ hsmall hk.1 ((Bk e.1).h U) ((Bk e.1).c ((Bk e.1).h U)) ((Bk e.1).hmin U) ((Bk e.1).cmin ((Bk e.1).h U))
    have hmR:=actualOldNativeChosenLogBasedMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U (advance e.1 e.2)
      hδ hsmall hk.2.1 ((Bk (advance e.1 e.2)).h U) ((Bk (advance e.1 e.2)).c ((Bk (advance e.1 e.2)).h U))
      ((Bk (advance e.1 e.2)).hmin U) ((Bk (advance e.1 e.2)).cmin ((Bk (advance e.1 e.2)).h U))
    have hmean:=actualOldNativeRawPhysicalMeanEndpoints432 (hNM:=hNM) (Tsel U) axialDecode member decode δF δQ Cn
      a U e hmL hmR hδ hsmall hmember hk.1 hk.2.1
    let P:=actualFirstProtectedConnectorMean432 U (D U e).rootL (D U e).rootR (D U e).lift
      (D U e).σL (D U e).σR 0 (D U e).zL (D U e).zR (D U e).r0 step.L step.J (D U e).axis (D U e).member
    have hrad:actualOldAmbientNormalizedRadius432 P=‖rawBondAverage432 G U a e‖:=by
      unfold P actualOldAmbientNormalizedRadius432
      rw [←actualOldNativePhysicalQuaternionAverageMatrix432 N U (D U e),
        actualOldNativeRawQuaternionRadius432,Real.sqrt_sq_eq_abs,abs_norm]
      exact congrArg norm hmean.symm
    have hmarg:1-δQ≤actualOldAmbientNormalizedRadius432 P:=by
      rw [hrad]
      have hh:=hk.2.2
      change 1-‖rawBondAverage432 G U a e‖<δQ at hh
      linarith
    have hn:P≠0:=by
      intro he
      rw [he] at hmarg
      simp [actualOldAmbientNormalizedRadius432] at hmarg
      linarith
    have hmarg':1-δQ≤actualOldAmbientNormalizedRadius432
        (actualOldAmbientProtectedConnectorMean432 (actualOldFrameAmbientPhysical432 U) rL rR T.lift
          (T.order e.1) (T.order (advance e.1 e.2)) 0 (D U e).zL (D U e).zR T.r0 step.L step.J e.2 T.member):=by
      rw [actualOldAmbientProtectedConnectorMeanPhysical432]
      exact hmarg
    have hb:=hK U (D U e).zL (D U e).zR hzL hzR hL.2.2.2 hR.2.2.2 hmarg'
    rw [actualOldAmbientProtectedDQPhysical432 N U (D U e) q color hn]
    exact hb.trans (le_max_left _ _)
  · simp only [if_neg hk,abs_zero]
    exact le_max_right _ _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedDQFixedBound432
