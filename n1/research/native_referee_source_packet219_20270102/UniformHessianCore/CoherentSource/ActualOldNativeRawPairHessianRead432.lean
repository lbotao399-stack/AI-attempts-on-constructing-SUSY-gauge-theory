import ActualOldNativeRawPairGradientRowRead432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I

theorem pairRestrictSingle432(x u:I)(i:FrameSlot I):
    pairRestrict432 x u (Pi.single i 1)=
      ∑p:PairRole432,if pairEndpointSlot432 x u p=i then pairRoleDir432 p else 0:=by
  rw [pairRestrictRead432,Fintype.sum_sum_type]
  apply Prod.ext
  · funext a
    simp only [pairEndpointSlot432,pairRoleDir432,Prod.fst_add,Prod.fst_sum,Finset.sum_apply,Pi.add_apply,apply_ite,Prod.fst_zero,Pi.zero_apply]
    simp only [ite_self,Pi.zero_apply,Finset.sum_const_zero,add_zero,apply_ite]
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_apply]; split <;> simp [Pi.single_apply]
    · intro c _ hne
      split <;> simp [Pi.single_apply,hne,Ne.symm hne]
    · simp
  · funext a
    simp only [pairEndpointSlot432,pairRoleDir432,Prod.snd_add,Prod.snd_sum,Finset.sum_apply,Pi.add_apply,apply_ite,Prod.snd_zero,Pi.zero_apply]
    simp only [ite_self,Pi.zero_apply,Finset.sum_const_zero,zero_add,apply_ite]
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_apply]; split <;> simp [Pi.single_apply]
    · intro c _ hne
      split <;> simp [Pi.single_apply,hne,Ne.symm hne]
    · simp

theorem pairHessianPullbackEntry432(A:F)(x u:I)(o:FrameOrder)(z:Z)(i j:FrameSlot I):
    pairHessianRowPullback432 A x u o z i (Pi.single j 1)=
      (1/24:ℝ)*pairPullbackHessian432 x u (pairHessianEntries432 (A x u o) (pairRestrict432 x u z)) i j:=by
  unfold pairHessianRowPullback432
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  rw [pairRestrictSingle432 x u i,pairRestrictSingle432 x u j]
  simp only [map_sum,ContinuousLinearMap.sum_apply]
  congr 1
  unfold pairPullbackHessian432 pairHessianEntries432
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hp:pairEndpointSlot432 x u p=i <;> by_cases hq:pairEndpointSlot432 x u q=j <;>
    simp [hp,hq]

def actualOldBasedObjectiveHessian432(A:F)(z:Z):Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun i j=>fderiv ℝ (fun zz:Z=>actualOldBasedFrameGradient432 A zz i) z (Pi.single j 1)
theorem actualOldBasedObjectiveHessianRead432(A:F)(z:Z):
    actualOldBasedObjectiveHessian432 A z=
      pairSumHessian432 (fun x u o=>pairHessianEntries432 (A x u o) (pairRestrict432 x u z)):=by
  ext i j
  unfold actualOldBasedObjectiveHessian432 pairSumHessian432
  rw [(actualOldBasedGradientRowDeriv432 A z i).fderiv]
  simp [pairHessianPullbackEntry432,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedObjectiveHessianRead432
