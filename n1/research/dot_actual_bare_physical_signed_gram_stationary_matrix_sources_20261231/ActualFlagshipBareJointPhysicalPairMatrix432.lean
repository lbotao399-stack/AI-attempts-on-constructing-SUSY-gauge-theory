import ActualFlagshipBareJointPhysicalLinearity432

/-! Actual same physical row matrix and prescribed weak-noise
load. Exact real pair-on-fields rebind and all-test-zero matrix
stationarity; no generic unproved normal equation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipBarePhysicalNoiseLoad432 (step:ActualOrdinaryHistoryStep)
    (B:FirstStationaryPotential M):ActualJointPositiveRow432 N M→ℝ:=
  fun r=>match r with
    | .inl _=>0
    | .inr e=>Real.sqrt step.κ*B e

def actualFlagshipBareJointRowPairWithB432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (W V:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M):ℝ:=
  ∑r:ActualJointPositiveRow432 N M,
    actualFlagshipBareJointPositiveRow432 steps step row data cutF read W r*
    (actualFlagshipBareJointPositiveRow432 steps step row data cutF read V r-
      actualFlagshipBarePhysicalNoiseLoad432 step B r)

theorem actualFlagshipBareJointPhysicalPairRealRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hκ:0≤step.κ)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (W V:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    (actualFlagshipBareJointRowPairWithB432 steps step row data cutF read W V B:ℂ)=
      actualFlagshipBareDirectPhysicalPair432 steps row (fun _=>(((step.L-1)/2:ℕ):ZMod N.val))
        (fun e=>(W (.inl e):ℂ)) (fun e=>(V (.inl e):ℂ))+
      actualOrdinaryPhysicalComplexNoisePair432 step data cutF
        (fun e=>(W (.inl e):ℂ)) (fun e=>(V (.inl e):ℂ))
        (fun e=>(W (.inr e):ℂ)) (fun e=>(V (.inr e):ℂ)) (fun e=>(B e:ℂ)):=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  unfold actualFlagshipBareJointRowPairWithB432
  push_cast
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (·+·)
  · unfold actualFlagshipBareDirectPhysicalPair432
    simp only [ActualJointPositiveRow432,Fintype.sum_prod_type,Fintype.sum_sum_type,
      actualFlagshipBarePhysicalNoiseLoad432,sub_zero]
    -- Both sides are all actual h,x,c and the two face-role lists.
    simp_rw [actualFlagshipBareDirectPhysicalRealRead432 steps step row data cutF read,
      Complex.conj_ofReal]
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
    -- Exchange finite physical face/color roster, never delete repeated paths.
    apply Finset.sum_congr rfl
    intro h _
    simp only [Finset.sum_add_distrib]
    congr 1 <;> (
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm])
  · unfold actualOrdinaryPhysicalComplexNoisePair432
    simp only [actualFlagshipBareJointPositiveRow432,actualFlagshipBarePhysicalNoiseLoad432]
    simp_rw [actualOrdinaryComplexZ1Real432 step hNM cutC cutF lift r0 σ hcover read]
    simp only [Complex.conj_ofReal,Complex.ofReal_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hs:(Real.sqrt step.κ:ℂ)*(Real.sqrt step.κ:ℂ)=(step.κ:ℂ):=by
      rw [←Complex.ofReal_mul,Real.mul_self_sqrt hκ]
    calc
      _=((Real.sqrt step.κ:ℂ)*(Real.sqrt step.κ:ℂ))*
        ((actualOrdinaryJointZ1_432 step data cutF read W e:ℂ)*
          ((actualOrdinaryJointZ1_432 step data cutF read V e:ℂ)-(B e:ℂ))):=by ring
      _=_:=by rw [hs]

theorem actualFlagshipBareJointPhysicalPairMatrix432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (W V:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let L:=actualFlagshipBareJointPhysicalColumns432 steps step row data cutF read
    let q:=actualFlagshipBareJointq432 steps step row data cutF read
    actualFlagshipBareJointRowPairWithB432 steps step row data cutF read W V B=
      ∑i:ActualJointTangent432 N M,W i*
      (q.mulVec V i-(Lᵀ).mulVec (actualFlagshipBarePhysicalNoiseLoad432 step B) i):=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let L:=actualFlagshipBareJointPhysicalColumns432 steps step row data cutF read
  let q:=actualFlagshipBareJointq432 steps step row data cutF read
  unfold actualFlagshipBareJointRowPairWithB432
  rw [←actualFlagshipBareJointColumnsMulVec432 steps step row hAbs hNM cutC cutF lift r0 σ hcover read W,
      ←actualFlagshipBareJointColumnsMulVec432 steps step row hAbs hNM cutC cutF lift r0 σ hcover read V]
  change (∑r:ActualJointPositiveRow432 N M,(L.mulVec W) r*
      ((L.mulVec V) r-actualFlagshipBarePhysicalNoiseLoad432 step B r))=_
  unfold q actualFlagshipBareJointq432
  simp only [←Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  simp_rw [Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm]
  ring

theorem actualFlagshipBareStationarityMatrixOfAllTests432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (V:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M)
    (hAll:∀W,actualFlagshipBareJointRowPairWithB432 steps step row
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover)
      cutF read W V B=0):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let L:=actualFlagshipBareJointPhysicalColumns432 steps step row data cutF read
    (actualFlagshipBareJointq432 steps step row data cutF read).mulVec V=
      (Lᵀ).mulVec (actualFlagshipBarePhysicalNoiseLoad432 step B):=by
  dsimp only
  funext i
  have h:=hAll (actualJointPhysicalUnit432 i)
  rw [actualFlagshipBareJointPhysicalPairMatrix432 steps step row hAbs hNM cutC cutF lift r0 σ hcover read] at h
  classical
  simp [actualJointPhysicalUnit432,ite_mul] at h
  exact sub_eq_zero.mp h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareStationarityMatrixOfAllTests432
