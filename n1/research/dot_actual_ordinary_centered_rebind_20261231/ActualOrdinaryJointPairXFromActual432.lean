import ActualOrdinaryUnrootedPairMixedRebind432
import ActualFirstRecordStationaryK1Rooted432
import ActualOrdinaryJointCenteredPairX432

/-! Actual ordinary centered X0 receiver from the complete actual
physical predictor patch constructor, not a root-centered
preliminary price. Native signed path integral is transported
through the literal current centered chart before taking the
true ordered weighted pair mean. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinaryNativeStationaryPathRead432 (L:ℕ)(cutF:Paper.Lattice N)
    (A:FirstStationaryPotential N)(c:Fin 3)(x:Site N.val)(p:List Step):
    sumSigned (fun e=>actualOrdinaryNativeStationaryPotential L cutF A (e,c)) x p=
      actualStationaryLinearPathIntegral A c (actualStationaryNativeCenterEquiv N L cutF x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [sumSigned,actualStationaryLinearPathIntegral,ih,
      actualStationaryNativeCenter_step]
    rcases s with j|j
    · rfl
    · change -A ((actualStationaryNativeCenterEquiv N L cutF (retreat x j),j),c)+_=
        -A (actualOccupiedPaperPositiveRead (actualStationaryNativeCenterEquiv N L cutF x)
          (.inr j),c)+_
      rw [show actualStationaryNativeCenterEquiv N L cutF (retreat x j)=
        actualOccupiedPaperEnd (actualStationaryNativeCenterEquiv N L cutF x) (.inr j)
        from actualStationaryNativeCenter_step L cutF x (.inr j)]
      rfl

theorem actualFrameOrderWeightActual432:
    (Fintype.card FrameOrder:ℝ)=24:=by
  norm_num [FrameOrder,Fintype.card_perm]

/-- Exact actual unrooted K on native patch equals Cold2's
literal current standard-coordinate pair path average. -/
theorem actualOrdinaryJointPairAverageFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (A:FirstStationaryPotential N)(y:Paper.Lattice M)(i:I)(c:Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryUnrootedPairMean432 (data.patch y)
      (actualOrdinaryNativeStationaryPotential step.L cutF A) (i,c)=
      actualOrdinaryJointPairAverage432 step data cutF A y i c:=by
  dsimp
  rw [actualOrdinaryUnrootedPairMeanRead432]
  unfold actualOrdinaryJointPairAverage432
  simp_rw [actualOrdinaryNativeStationaryPathRead432]
  simp only [actualOrdinaryPredictorDataFromPatches,actualOrderedFrameTable]
  rw [actualFrameOrderWeightActual432]
  simp_rw [←Finset.mul_sum]
  have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp [hp]
  ring

/-- The literal physical root-fixed frame derivative is K(root)-K(x)
from the previous true H/G and forward frame derivative, no assumed
rooted slope or arbitrary stationarity. -/
theorem actualOrdinaryJointRootedFrameFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (A:FirstStationaryPotential N)(y:Paper.Lattice M)(i:I)(c:Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointRootedFrame1_432 step data cutF read A y i c=
      actualOrdinaryJointPairAverage432 step data cutF A y
        (actualOrdinaryJointRoot432 step data y) c-
      actualOrdinaryJointPairAverage432 step data cutF A y i c:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let W:=data.patch y
  let C:=actualOrderedFrameRouteCertificate (actualOrdinaryNativeRoot step hNM cutC y) lift (σ y)
  let B:=actualOrdinaryNativeStationaryPotential step.L cutF A
  have hpre:W.preliminary r0=[]:=
    actualOrdinaryPredictorData_patchRoot step hNM cutC lift r0 σ hcover hroot y
  have ht:=actualColorCoeffEntryDerivative432 _ _
    (actualOrdinaryRootedFrameGermTangent432 W r0 i B) c
  rw [actualFrameLieColorCoeff432,
    actualOrdinaryRootFrameTangentResponse432 W C r0 i B c hpre] at ht
  have hr:actualOrdinaryJointRoot432 step data y=r0:=rfl
  change fderiv ℝ (fun t=>actualOrdinaryPredictorLieRead
    (actualOrdinaryRootedFrameGerm W (actualOrdinaryJointRoot432 step data y) i B t) c) 0 1=_
  rw [hr,fderiv_apply_one_eq_deriv]
  change deriv (fun t=>colorCoeff (actualOrdinaryRootedFrameGerm W r0 i B t) c) 0=_
  rw [ht.deriv]
  have hK (j:I):frameResponse W.site W.pair W.weight (fun e=>B (e,c)) j=
      -actualOrdinaryJointPairAverage432 step data cutF A y j c:=by
    rw [←actualOrdinaryJointPairAverageFromActual432 step hNM cutC cutF lift r0 σ hcover A y j c]
    rw [actualOrdinaryUnrootedPairMeanRead432]
    unfold frameResponse
    ring
  rw [hK i,hK r0]
  ring

/-- Complete literal physical X0 = weighted centered ordered pair
response. All root and sample identity inputs are actual patch
geometry and actual original normalized J-fold mass. -/
theorem actualOrdinaryJointPairXFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (v:ActualJointTangent432 N M→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointXAction432 step data cutF read v=
      actualOrdinaryJointPairX432 step data cutF read v:=by
  dsimp
  apply actualOrdinaryJointPairX_eq432
  · have h:=actualFirstRecordOffsetWeight432 (L:=step.L) (J:=step.J) step.hL
    simpa [Finset.sum_const,nsmul_eq_mul,mul_comm] using h
  · intro y i c
    exact actualOrdinaryJointRootedFrameFromActual432 step hNM cutC cutF lift r0 σ hcover hroot
      read (fun j=>v (.inl j)) y i c

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointPairXFromActual432
