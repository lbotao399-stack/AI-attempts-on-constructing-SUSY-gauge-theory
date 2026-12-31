import ActualOrdinaryJointPairXFromActual432
import ActualOrdinaryJointCenteredStraightQ432

/-! Actual ordinary centered Q1 is the true same-roster straight
connector row. Bind the previous hroot/hleft/hright from the
literal current predictor germ and actual common ordered sample
constructor, not a new fitted row or deduplicated draw. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {IL IR JL JR:Type}
  [Fintype IL][Nonempty IL][DecidableEq IL][Fintype JL]
  [Fintype IR][Nonempty IR][DecidableEq IR][Fintype JR]

theorem actualOrdinaryPredictorK1TangentMean432
    (L J:ℕ)(WL:ActualFramePairRoutes n IL JL)(WR:ActualFramePairRoutes n IR JR)
    (R:ActualOrdinaryBondStationaryRoster n L J IL IR)(A:ActualFrameInput n)(c:Fin 3):
    actualOrdinaryPredictorK1 L J WL WR R A c=
      ∑d:ActualFirstVariableOffsetChoice L J,
        ((1:ℝ)/(L:ℝ)^(4*J))*actualOrdinaryConnectorTangent432 L J WL WR R A d c:=by
  unfold actualOrdinaryPredictorK1
  rw [fderiv_apply_one_eq_deriv]
  simp_rw [actualOrdinaryBondAverageLieReadMean432]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro d _
  exact (actualOrdinaryConnectorTangentColor432 L J WL WR R A d c).const_mul _

end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinaryConnectorPointSucc432 (x:Paper.Lattice N)(i:Fin 4)(r:ℕ):
    actualOrdinaryJointConnectorPoint432 (x+Paper.unitStep i) i r=
      actualOrdinaryJointConnectorPoint432 x i (r+1):=by
  funext μ
  by_cases h:μ=i <;>
    simp [actualOrdinaryJointConnectorPoint432,Paper.unitStep,h,Pi.add_apply,Nat.cast_add] <;> ring

theorem actualOrdinaryConnectorPathRead432
    (A:FirstStationaryPotential N)(c:Fin 3)(x:Paper.Lattice N)(i:Fin 4)(l:ℕ):
    actualStationaryLinearPathIntegral A c x (List.replicate l (.inl i))=
      ∑r∈Finset.range l,A ((actualOrdinaryJointConnectorPoint432 x i r,i),c):=by
  induction l generalizing x with
  | zero=>simp [actualStationaryLinearPathIntegral]
  | succ l ih=>
    rw [List.replicate_succ,actualStationaryLinearPathIntegral,ih,Finset.sum_range_succ']
    simp [actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd,
      actualOrdinaryConnectorPointSucc432,actualOrdinaryJointConnectorPoint432] <;> ring

/-- Literal actual rooted frame derivative read equals the forward
root-frame tangent already proved, without a separate fitted
K(root)−K(member) or new normalization. -/
theorem actualOrdinaryJointRootedFrame1Tangent432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (A:FirstStationaryPotential N)(y:Paper.Lattice M)(i:I)(c:Fin 3):
    actualOrdinaryJointRootedFrame1_432 step data cutF read A y i c=
      actualOrdinaryRootFrameTangent432 (data.patch y) (actualOrdinaryJointRoot432 step data y)
        i (actualOrdinaryNativeStationaryPotential step.L cutF A) c:=by
  unfold actualOrdinaryJointRootedFrame1_432
  rw [fderiv_apply_one_eq_deriv]
  have h:=actualColorCoeffEntryDerivative432 _ _
    (actualOrdinaryRootedFrameGermTangent432 (data.patch y)
      (actualOrdinaryJointRoot432 step data y) i
      (actualOrdinaryNativeStationaryPotential step.L cutF A)) c
  rw [actualFrameLieColorCoeff432] at h
  exact h.deriv

/-- Exact literal physical Qhat1 straight output from actual true
common patch constructor. All three prior cancellation receipts
come from the actual K1 tangent and same sample functions. -/
theorem actualOrdinaryJointCenteredStraightFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (A:FirstStationaryPotential N):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointCenteredQ1_432 step data cutF read A=
      actualOrdinaryJointStraightQ1_432 step data cutF A:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  funext e
  apply actualOrdinaryJointCenteredStraight432
  · unfold actualOrdinaryStationaryQ1
    rw [actualOrdinaryPredictorK1TangentMean432,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    unfold actualOrdinaryConnectorTangent432
    have hL:(data.bonds e.1).leftRoot=actualOrdinaryJointRoot432 step data e.1.1:=rfl
    have hR:(data.bonds e.1).rightRoot=
      actualOrdinaryJointRoot432 step data (e.1.1+Paper.unitStep e.1.2):=rfl
    have haxis:(data.bonds e.1).axis=e.1.2:=rfl
    rw [hL,hR,haxis,←actualOrdinaryJointRootedFrame1Tangent432 step data cutF read A,
      ←actualOrdinaryJointRootedFrame1Tangent432 step data cutF read A,
      actualOrdinaryNativeStationaryPathRead432,actualOrdinaryConnectorPathRead432]
    rfl
  · rfl
  · rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointCenteredStraightFromActual432
