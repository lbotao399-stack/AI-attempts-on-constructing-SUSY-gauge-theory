import ActualOldNativePhysicalPauliSignedColumn432
import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldFrameExpGauge432
/-! Exact original physical insertion and genuine constant Pauli
gauge commute. A single original direct column is multiplied only
by its own color sign, so the same physical inserted curve is
reparametrized by ±t, not re-selected by an unrelated fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
variable {n:ℕ}[NeZero n]
theorem actualOldNativePhysicalPauliInputGauge432(a:Fin 3)(z:ActualFrameInput n)(q:Link n×Fin 3):
    actualOldFrameInputGauge432 (fun _=>actualOldNativePhysicalPauliHalfTurn432 a) z q=
      actualOldNativePhysicalPauliSign432 a q.2*z q:=by
  unfold actualOldFrameInputGauge432 actualOldRootColorRotate432
  simp_rw [actualOldNativePhysicalPauliHalfTurnAdj432]
  simp [ite_mul,eq_comm,actualOldNativePhysicalPauliSign432]
theorem actualOldNativePhysicalInsertedGauge432(g:Site n→SU2)(U:Config n)(z:ActualFrameInput n):
    actualOldPhysicalInsertedField432 (actualOldJetGaugeField432 g U) (actualOldFrameInputGauge432 g z)=
      actualOldJetGaugeField432 g (actualOldPhysicalInsertedField432 U z):=by
  funext e
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental ((actualOldPhysicalInsertedField432 (actualOldJetGaugeField432 g U) (actualOldFrameInputGauge432 g z)) e)=
    fundamental (actualOldJetGaugeField432 g (actualOldPhysicalInsertedField432 U z) e)
  simp only [actualOldPhysicalInsertedField432,actualOldJetGaugeField432,fund_mul,
    actualOldFrameInputGauge432,actualFrameExpGroupMatrix]
  rw [actualOldFrameExpGauge432]
  rw [show (fundamental (g e.1)*actualFrameExp (fun c=>z (e,c))*fundamental (g e.1)⁻¹)*
    (fundamental (g e.1)*fundamental (U e)*fundamental (g (advance e.1 e.2))⁻¹)=
      fundamental (g e.1)*actualFrameExp (fun c=>z (e,c))*(fundamental (g e.1)⁻¹*fundamental (g e.1))*
      fundamental (U e)*fundamental (g (advance e.1 e.2))⁻¹ by noncomm_ring,
    actualOldFundProductInv432,mul_one]
  noncomm_ring
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem actualOldNativePhysicalPauliUnitInput432(a:Fin 3)(q:ActualOldDirectCol432 N):
    actualOldFrameInputGauge432 (fun _=>actualOldNativePhysicalPauliHalfTurn432 a) (actualOldDirectFrameInput432 N q)=
      actualOldNativePhysicalPauliSign432 a q.2•actualOldDirectFrameInput432 N q:=by
  funext p
  rw [actualOldNativePhysicalPauliInputGauge432]
  by_cases h:p=q
  · subst p; simp [actualOldDirectFrameInput432]
  · simp [actualOldDirectFrameInput432,h]
theorem actualOldNativePhysicalPauliUnitInsertion432(a:Fin 3)(U:Config N.val)(q:ActualOldDirectCol432 N)(t:ℝ):
    actualOldPhysicalInsertedField432 (actualOldNativePhysicalPauliField432 a U)
      ((actualOldNativePhysicalPauliSign432 a q.2*t)•actualOldDirectFrameInput432 N q)=
    actualOldNativePhysicalPauliField432 a (actualOldPhysicalInsertedField432 U (t•actualOldDirectFrameInput432 N q)):=by
  have h:=actualOldNativePhysicalInsertedGauge432 (fun _=>actualOldNativePhysicalPauliHalfTurn432 a) U (t•actualOldDirectFrameInput432 N q)
  rw [actualOldFrameInputGaugeSmul432,actualOldNativePhysicalPauliUnitInput432,smul_smul,mul_comm t] at h
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalInsertedGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliUnitInput432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliUnitInsertion432
