import ActualOldNativeRawPairGradientRead432
import ActualOldNativeRawCompletedHessianRead432

/-! Literal card-I scaled actual based gradient as two normalized
endpoint-role sums. Coincident pair endpoints contribute to both
roles; no diagonal term is deleted. This is the exact cardinal
cancellation needed before L, not just before physical period. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "B"=>ActualOldBasedMatrixBank432 I

def rawTopNativeActualPairGradientRole432(A:PairBank432)(z:PairFrame432)(r:PairRole432):ℝ:=
  pairGradient432 A z (pairRoleDir432 r)

theorem rawTopNativePairRestrictSingle432(x u i:I)(c:Fin 3):
    pairRestrict432 x u (Pi.single (i,c) (1:ℝ))=
      (if x=i then pairRoleDir432 (.inl c) else 0)+
      (if u=i then pairRoleDir432 (.inr c) else 0):=by
  rw [pairRestrictRead432]
  apply Prod.ext <;>funext j
  · by_cases hx:x=i <;>by_cases hu:u=i <;>
      simp [hx,hu,pairRoleDir432,Pi.single_apply,Prod.mk.injEq]
  · by_cases hx:x=i <;>by_cases hu:u=i <;>
      simp [hx,hu,pairRoleDir432,Pi.single_apply,Prod.mk.injEq]

theorem rawTopNativeActualPairGradientPullbackRead432(A:B)(x u i:I)(o:FrameOrder)(z:Z)(c:Fin 3):
    pairGradientPullback432 A x u o z (Pi.single (i,c) (1:ℝ))=
      (if x=i then (1/24:ℝ)*rawTopNativeActualPairGradientRole432 (A x u o) (pairRestrict432 x u z) (.inl c) else 0)+
      (if u=i then (1/24:ℝ)*rawTopNativeActualPairGradientRole432 (A x u o) (pairRestrict432 x u z) (.inr c) else 0):=by
  unfold pairGradientPullback432
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,rawTopNativePairRestrictSingle432,map_add,smul_eq_mul,mul_add]
  by_cases hx:x=i <;>by_cases hu:u=i <;>
    simp [hx,hu,rawTopNativeActualPairGradientRole432]

theorem rawTopNativeActualBasedGradientNormalizedRead432(A:B)(z:Z)(i:I)(c:Fin 3):
    (Fintype.card I:ℝ)*actualOldBasedFrameGradient432 A z (i,c)=
      (Fintype.card I:ℝ)⁻¹*
        ((∑u:I,∑o:FrameOrder,(1/24:ℝ)*rawTopNativeActualPairGradientRole432 (A i u o) (pairRestrict432 i u z) (.inl c))+
         (∑x:I,∑o:FrameOrder,(1/24:ℝ)*rawTopNativeActualPairGradientRole432 (A x i o) (pairRestrict432 x i z) (.inr c))):=by
  classical
  let C:ℝ:=Fintype.card I
  have hC:0<C:=by unfold C; exact_mod_cast (show 0<Fintype.card I from Fintype.card_pos)
  unfold actualOldBasedFrameGradient432
  rw [actualOldBasedGradientPullback432]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sum_apply]
  simp_rw [rawTopNativeActualPairGradientPullbackRead432]
  simp only [Finset.sum_add_distrib]
  have hL:(∑x:I,∑u:I,∑o:FrameOrder,if x=i then
      (1/24:ℝ)*rawTopNativeActualPairGradientRole432 (A x u o) (pairRestrict432 x u z) (.inl c) else 0)=
    ∑u:I,∑o:FrameOrder,(1/24:ℝ)*rawTopNativeActualPairGradientRole432 (A i u o) (pairRestrict432 i u z) (.inl c):=by
      rw [Finset.sum_eq_single i]
      · simp
      · intro y _ hy; simp [hy]
      · simp
  have hR:(∑x:I,∑u:I,∑o:FrameOrder,if u=i then
      (1/24:ℝ)*rawTopNativeActualPairGradientRole432 (A x u o) (pairRestrict432 x u z) (.inr c) else 0)=
    ∑x:I,∑o:FrameOrder,(1/24:ℝ)*rawTopNativeActualPairGradientRole432 (A x i o) (pairRestrict432 x i z) (.inr c):=by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single i]
      · simp
      · intro y _ hy; simp [hy]
      · simp
  rw [hL,hR]
  change C*((C^2)⁻¹*_)=C⁻¹*_
  field_simp [hC.ne']

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualBasedGradientNormalizedRead432
