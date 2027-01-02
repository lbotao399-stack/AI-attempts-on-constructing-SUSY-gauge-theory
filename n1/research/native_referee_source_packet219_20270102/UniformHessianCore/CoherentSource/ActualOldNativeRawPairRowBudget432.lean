import ActualOldNativeRawFixedPairHessian432
/-! A cardinal-uniform completed Hessian bound from six-dimensional local
blocks. The term is the actual double pullback of each endpoint pair,
including coincident endpoints where both indicators contribute. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
def pairEndpointSlot432(x u:I)(p:PairRole432):FrameSlot I:=
  match p with
  | .inl a=>(x,a)
  | .inr a=>(u,a)
def pairPullbackHessian432(x u:I)(H:PairRole432→PairRole432→ℝ):
    Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun i j=>∑p:PairRole432,∑q:PairRole432,
    if pairEndpointSlot432 x u p=i ∧ pairEndpointSlot432 x u q=j then H p q else 0

theorem pairPullbackHessianRowBound432(x u:I)(H:PairRole432→PairRole432→ℝ)
    (η:ℝ)(hη:0≤η)(hH:∀p q,|H p q|≤η)(i:FrameSlot I):
    (∑j:FrameSlot I,|pairPullbackHessian432 x u H i j|)≤
      (if x=i.1 then 36*η else 0)+(if u=i.1 then 36*η else 0):=by
  classical
  have hs (p:PairRole432)(q:PairRole432):
      (∑j:FrameSlot I,|if pairEndpointSlot432 x u p=i ∧ pairEndpointSlot432 x u q=j then H p q else 0|)
      ≤ if pairEndpointSlot432 x u p=i then η else 0:=by
    by_cases hp:pairEndpointSlot432 x u p=i
    · simp only [hp,true_and,if_true,apply_ite,abs_zero]
      simpa using hH p q
    · simp [hp]
  calc
    _≤∑j:FrameSlot I,∑p:PairRole432,∑q:PairRole432,
      |if pairEndpointSlot432 x u p=i ∧ pairEndpointSlot432 x u q=j then H p q else 0|:=by
      apply Finset.sum_le_sum; intro j _
      unfold pairPullbackHessian432
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _=>Finset.abs_sum_le_sum_abs _ _))
    _=∑p:PairRole432,∑q:PairRole432,∑j:FrameSlot I,
      |if pairEndpointSlot432 x u p=i ∧ pairEndpointSlot432 x u q=j then H p q else 0|:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      exact Finset.sum_comm
    _≤∑p:PairRole432,∑q:PairRole432,if pairEndpointSlot432 x u p=i then η else 0:=by
      apply Finset.sum_le_sum; intro p _
      apply Finset.sum_le_sum; intro q _
      exact hs p q
    _≤_:=by
      rw [Fintype.sum_sum_type]
      simp only [pairEndpointSlot432,Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,nsmul_eq_mul]
      have hx:(∑a:Fin 3,6*(if (x,a)=i then η else 0))≤(if x=i.1 then 36*η else 0):=by
        by_cases h:x=i.1
        · rw [if_pos h]
          calc
            _≤∑a:Fin 3,6*η:=by apply Finset.sum_le_sum;intro a _;split <;> linarith
            _≤_:=by simp <;> linarith
        · rw [if_neg h]
          have hne:∀a:Fin 3,(x,a)≠i:=fun a he=>h (congrArg Prod.fst he)
          simp [hne]
      have hu:(∑a:Fin 3,6*(if (u,a)=i then η else 0))≤(if u=i.1 then 36*η else 0):=by
        by_cases h:u=i.1
        · rw [if_pos h]
          calc
            _≤∑a:Fin 3,6*η:=by apply Finset.sum_le_sum;intro a _;split <;> linarith
            _≤_:=by simp <;> linarith
        · rw [if_neg h]
          have hne:∀a:Fin 3,(u,a)≠i:=fun a he=>h (congrArg Prod.fst he)
          simp [hne]
      rw [show (3:ℝ)+3=6 by norm_num]
      exact add_le_add hx hu
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.pairPullbackHessianRowBound432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
def pairSumHessian432(H:I→I→FrameOrder→PairRole432→PairRole432→ℝ):
    Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹ •
    ∑x:I,∑u:I,∑o:FrameOrder,(1/24:ℝ) • pairPullbackHessian432 x u (H x u o)

theorem pairPullbackHessianNormBudget432(H:I→I→FrameOrder→PairRole432→PairRole432→ℝ)
    (η:ℝ)(hη:0≤η)(hH:∀x u o p q,|H x u o p q|≤η):
    ‖(Fintype.card I:ℝ) • pairSumHessian432 H‖≤72*η:=by
  classical
  have hn:(Fintype.card I:ℝ)>0:=by exact_mod_cast Fintype.card_pos
  have horder:Fintype.card FrameOrder=24:=by decide
  rw [Matrix.linfty_opNorm_def]
  have hpos:0≤72*η:=by positivity
  rw [←Real.coe_toNNReal _ hpos,NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i _
  rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ hpos,NNReal.coe_sum]
  change (∑j:FrameSlot I,‖((Fintype.card I:ℝ) • pairSumHessian432 H) i j‖)≤72*η
  have hscalar:(Fintype.card I:ℝ)*((Fintype.card I:ℝ)^2)⁻¹=(Fintype.card I:ℝ)⁻¹:=by field_simp
  simp only [pairSumHessian432,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,←mul_assoc,hscalar]
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr hn.le)]
  rw [←Finset.mul_sum]
  calc
    _≤(Fintype.card I:ℝ)⁻¹*∑j:FrameSlot I,∑x:I,∑u:I,∑o:FrameOrder,
          (1/24:ℝ)*|pairPullbackHessian432 x u (H x u o) i j|:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro j _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum; intro x _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum; intro u _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum; intro o _
      rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(1/24:ℝ))]
    _=(Fintype.card I:ℝ)⁻¹*∑x:I,∑u:I,∑o:FrameOrder,
          (1/24:ℝ)*∑j:FrameSlot I,|pairPullbackHessian432 x u (H x u o) i j|:=by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro o _
      rw [Finset.mul_sum]
    _≤(Fintype.card I:ℝ)⁻¹*∑x:I,∑u:I,∑o:FrameOrder,
          (1/24:ℝ)*((if x=i.1 then 36*η else 0)+(if u=i.1 then 36*η else 0)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro o _
      exact mul_le_mul_of_nonneg_left (pairPullbackHessianRowBound432 x u (H x u o) η hη (hH x u o) i) (by positivity)
    _=72*η:=by
      have hO (x u:I):
        (∑o:FrameOrder,(1/24:ℝ)*((if x=i.1 then 36*η else 0)+(if u=i.1 then 36*η else 0)))=
          ((if x=i.1 then 36*η else 0)+(if u=i.1 then 36*η else 0)):=by
        simp [Finset.sum_const,horder,nsmul_eq_mul]
        <;> ring
      simp_rw [hO]
      rw [show (∑x:I,∑u:I,((if x=i.1 then 36*η else 0)+(if u=i.1 then 36*η else 0)))=
        (Fintype.card I:ℝ)*(36*η)+(Fintype.card I:ℝ)*(36*η) by
          simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
          rw [←Finset.mul_sum]
          simp]
      field_simp
      <;> ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.pairPullbackHessianNormBudget432
