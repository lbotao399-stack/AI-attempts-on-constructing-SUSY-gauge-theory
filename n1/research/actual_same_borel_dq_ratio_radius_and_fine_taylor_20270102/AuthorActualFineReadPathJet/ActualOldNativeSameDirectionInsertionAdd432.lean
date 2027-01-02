import Step05ActualRawTopFrameExpMatrixSeries432Rebound
import ActualOldNativePhysicalInputInsertion432
import Mathlib.Analysis.Normed.Algebra.Exponential
/-! Same physical fine direction only: exact exponential addition.
No exchange of distinct original ordered marks. Enables a local jet
at each actual inserted base to be used on the original real segment. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section

theorem actualOldNativeFrameLieRealSmul432(v:Fin 3→ℝ)(t:ℝ):
    actualFrameLie (t•v)=t•actualFrameLie v:=by
  unfold actualFrameLie
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ext i j
  simp [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Matrix.smul_apply,Complex.real_smul]
  <;> ring

theorem actualOldNativeSameDirectionFrameExpAdd432(v:Fin 3→ℝ)(s t:ℝ):
    actualFrameExpGroup ((s+t)•v)=actualFrameExpGroup (s•v)*actualFrameExpGroup (t•v):=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup ((s+t)•v))=fundamental (actualFrameExpGroup (s•v)*actualFrameExpGroup (t•v))
  rw [fund_mul,rawTopActualFrameExpGroupMatrix432,rawTopActualFrameExpGroupMatrix432,rawTopActualFrameExpGroupMatrix432,
    actualOldNativeFrameLieRealSmul432,actualOldNativeFrameLieRealSmul432,actualOldNativeFrameLieRealSmul432,add_smul]
  have hComm:Commute (s•actualFrameLie v) (t•actualFrameLie v):=by
    change (s•actualFrameLie v)*(t•actualFrameLie v)=(t•actualFrameLie v)*(s•actualFrameLie v)
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm s t]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℂ) hComm
    ((NormedSpace.expSeries_radius_eq_top ℂ Mat2).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ Mat2).symm ▸ edist_lt_top _ _)

variable {n:ℕ}[NeZero n]
theorem actualOldNativeSameDirectionInsertionAdd432(U:Config n)(a:ActualFrameInput n)(s t:ℝ):
    actualOldPhysicalInsertedField432 (actualOldPhysicalInsertedField432 U (t•a)) (s•a)=
      actualOldPhysicalInsertedField432 U ((s+t)•a):=by
  funext e
  unfold actualOldPhysicalInsertedField432
  change actualFrameExpGroup (s•fun c:Fin 3=>a (e,c))*
      (actualFrameExpGroup (t•fun c:Fin 3=>a (e,c))*U e)=_
  rw [←mul_assoc,←actualOldNativeSameDirectionFrameExpAdd432]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrameLieRealSmul432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameDirectionFrameExpAdd432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameDirectionInsertionAdd432
