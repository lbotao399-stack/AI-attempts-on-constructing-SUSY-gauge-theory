import ActualOldNativeRawFixedPairHessian432
import OriginalActualFrameRowMinimizer851
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic
import ActualOldCompactGivenMinSameRaw432
import ActualOldFrameWeakStationaryUnique432
import ActualOldNativeRawBasedHessianAmbientCore432
import ActualOldNativeRawBasedMinUnique432
import ActualOldOrderedFrameRouteCertificate432

/-! Exact native client: ActualOldNativeRawFixedPairHessianEntryRadius432 -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
-- Finite coordinate projection is 1-Lipschitz in the sup metric.
theorem pairHessianEntryMetricBound432 (B C:PairRole432→PairRole432→ℝ)(p q:PairRole432):
    |B p q-C p q|≤dist B C:=by
  rw [dist_eq_norm]
  exact (norm_le_pi_norm ((B-C) p) q).trans (norm_le_pi_norm (B-C) p)
theorem pairHessianRadius432(η:ℝ)(hη:0<η):
    ∃r:ℝ,0<r∧∀A:PairBank432,∀z:PairFrame432,
      ‖A-(fun i j=>(1:Mat2) i j)‖<r→‖z‖<r→
      ∀p q,|pairHessianEntries432 A z p q-pairHessianEntries432 (fun i j=>(1:Mat2) i j) 0 p q|≤η:=by
  obtain ⟨r,hr,hc⟩:=pairHessianMetricRadius432 η hη
  refine ⟨r,hr,?_⟩
  intro A z hA hz p q
  let A0:PairBank432:=fun i j=>(1:Mat2) i j
  have hd:dist (A,z) (A0,0)<r:=by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,sub_zero,max_lt_iff]
    exact ⟨hA,hz⟩
  let B:PairRole432→PairRole432→ℝ:=pairHessianEntries432 A z
  let C:PairRole432→PairRole432→ℝ:=pairHessianEntries432 A0 0
  have hdist:dist B C<η:=hc (A,z) hd
  have hentry:|B p q-C p q|≤dist B C:=pairHessianEntryMetricBound432 B C p q
  exact hentry.trans hdist.le
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.pairHessianRadius432

/-! Exact native client: ActualOldNativeRawPairRowBudget432 -/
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

/-! Exact native client: ActualOldNativeRawFrameProjectionBudget432 -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldNativeFrameMeanNorm432:
    ‖frameMeanMatrix (I:=I)‖≤1:=by
  rw [Matrix.linfty_opNorm_def]
  norm_num
  intro a b
  rw [←NNReal.coe_le_coe,NNReal.coe_sum]
  let i:FrameSlot I:=(a,b)
  change (∑j:FrameSlot I,|frameMeanMatrix i j|)≤1
  have hnonneg:∀j:FrameSlot I,0≤frameMeanMatrix i j:=by
    intro j;unfold frameMeanMatrix;split <;> positivity
  simp_rw [abs_of_nonneg (hnonneg _)]
  exact (frameMeanRow i).le
theorem actualOldNativeFramePNorm432:
    ‖frameP (I:=I)‖≤2:=by
  rw [frameP_eq]
  have hh:=norm_sub_le (1:Matrix (FrameSlot I) (FrameSlot I) ℝ) frameMeanMatrix
  rw [norm_one] at hh
  exact hh.trans (by linarith [actualOldNativeFrameMeanNorm432 (I:=I)])

theorem actualOldNativeFrameProjectionBudget432
    (H:I→I→FrameOrder→PairRole432→PairRole432→ℝ)
    (η:ℝ)(hη:0≤η)(hH:∀x u o p q,|H x u o p q|≤η):
    ‖frameP*((Fintype.card I:ℝ) • pairSumHessian432 H)*frameP‖≤288*η:=by
  have hP:=actualOldNativeFramePNorm432 (I:=I)
  have hS:=pairPullbackHessianNormBudget432 H η hη hH
  have h1:=Matrix.linfty_opNorm_mul (frameP (I:=I)) ((Fintype.card I:ℝ) • pairSumHessian432 H)
  have h2:=Matrix.linfty_opNorm_mul (frameP*((Fintype.card I:ℝ) • pairSumHessian432 H)) frameP
  exact h2.trans ((mul_le_mul_of_nonneg_right
    (h1.trans (mul_le_mul hP hS (norm_nonneg _) (by norm_num))) (norm_nonneg _)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hP (show 0≤2*(72*η) by positivity)]))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFrameProjectionBudget432

/-! Exact native client: ActualOldNativeRawPairGradientRead432 -/
/-! Exact derivative pullback from the same original based objective
into the fixed two-endpoint pair. Coincident endpoints retain both roles. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I

def pairRestrictLeft432(x:I):Z→L[ℝ](Fin 3→ℝ):=
  ContinuousLinearMap.pi (fun c=>ContinuousLinearMap.proj (x,c))
def pairRestrict432(x u:I):Z→L[ℝ]PairFrame432:=
  (pairRestrictLeft432 x).prod (pairRestrictLeft432 u)

theorem pairRestrictRead432(x u:I)(z:Z):
    pairRestrict432 x u z=(fun a=>z (x,a),fun a=>z (u,a)):=rfl

theorem actualOldPairObjectiveRead432(A:F)(z:Z):
    actualOldBasedObjective432 A z=((Fintype.card I:ℝ)^2)⁻¹*
      ∑x:I,∑u:I,∑o:FrameOrder,(1/24:ℝ)*pairObjective432 (A x u o) (pairRestrict432 x u z):=by
  rfl

theorem pairObjectiveFixedBankDeriv432(A:PairBank432)(z:PairFrame432):
    HasFDerivAt (fun zz:PairFrame432=>pairObjective432 A zz) (pairGradient432 A z) z:=by
  rw [pairGradientJoint432]
  let P:PairFrame432→PairAll432:=fun z=>(A,z)
  have hP:HasFDerivAt P pairFrameEmbed432 z:=
    (hasFDerivAt_const A z).prodMk (hasFDerivAt_id z)
  have hd:=((pairObjectiveSmooth432).differentiable (by simp) (A,z)).hasFDerivAt
  exact hd.comp z hP
theorem pairGradientFixedBankDeriv432(A:PairBank432)(z:PairFrame432):
    HasFDerivAt (fun zz:PairFrame432=>pairGradient432 A zz) (pairHessian432 A z) z:=by
  rw [pairHessianJoint432]
  let P:PairFrame432→PairAll432:=fun z=>(A,z)
  have hP:HasFDerivAt P pairFrameEmbed432 z:=
    (hasFDerivAt_const A z).prodMk (hasFDerivAt_id z)
  have hd:=((pairGradientJointSmooth432).differentiable (by simp) (A,z)).hasFDerivAt
  exact hd.comp z hP

def pairObjectivePullback432(A:F)(x u:I)(o:FrameOrder)(z:Z):ℝ:=
  (1/24:ℝ)*pairObjective432 (A x u o) (pairRestrict432 x u z)
def pairGradientPullback432(A:F)(x u:I)(o:FrameOrder)(z:Z):Z→L[ℝ]ℝ:=
  (1/24:ℝ) • (pairGradient432 (A x u o) (pairRestrict432 x u z)).comp (pairRestrict432 x u)

theorem pairObjectivePullbackDeriv432(A:F)(x u:I)(o:FrameOrder)(z:Z):
    HasFDerivAt (pairObjectivePullback432 A x u o) (pairGradientPullback432 A x u o z) z:=by
  have hd:(HasFDerivAt (fun zz:PairFrame432=>pairObjective432 (A x u o) zz)
      (pairGradient432 (A x u o) (pairRestrict432 x u z)) (pairRestrict432 x u z)):=
    pairObjectiveFixedBankDeriv432 (A x u o) (pairRestrict432 x u z)
  have hc:=hd.comp z (pairRestrict432 x u).hasFDerivAt
  exact hc.const_mul (1/24:ℝ)

set_option maxHeartbeats 2000000 in
theorem actualOldBasedGradientPullback432(A:F)(z:Z):
    fderiv ℝ (fun zz:Z=>actualOldBasedObjective432 A zz) z=
    ((Fintype.card I:ℝ)^2)⁻¹ •
      ∑x:I,∑u:I,∑o:FrameOrder,pairGradientPullback432 A x u o z:=by
  have hd:HasFDerivAt (fun zz:Z=>∑x:I,∑u:I,∑o:FrameOrder,pairObjectivePullback432 A x u o zz)
      (∑x:I,∑u:I,∑o:FrameOrder,pairGradientPullback432 A x u o z) z:=by
    apply HasFDerivAt.fun_sum
    intro x _
    apply HasFDerivAt.fun_sum
    intro u _
    apply HasFDerivAt.fun_sum
    intro o _
    exact pairObjectivePullbackDeriv432 A x u o z
  have hh:=hd.const_mul ((Fintype.card I:ℝ)^2)⁻¹
  rw [show (fun zz:Z=>actualOldBasedObjective432 A zz)=(fun zz:Z=>((Fintype.card I:ℝ)^2)⁻¹*
    ∑x:I,∑u:I,∑o:FrameOrder,pairObjectivePullback432 A x u o zz) by funext zz; rfl]
  exact hh.fderiv
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedGradientPullback432


/-! Exact native client: ActualOldNativeRawPairGradientRowRead432 -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I

theorem actualOldBasedGradientRowPullback432(A:F)(z:Z)(i:FrameSlot I):
    actualOldBasedFrameGradient432 A z i=
    ((Fintype.card I:ℝ)^2)⁻¹*
      ∑x:I,∑u:I,∑o:FrameOrder,(1/24:ℝ)*
        (pairGradient432 (A x u o) (pairRestrict432 x u z))
          (pairRestrict432 x u (Pi.single i 1)):=by
  unfold actualOldBasedFrameGradient432
  rw [actualOldBasedGradientPullback432]
  simp [pairGradientPullback432]

def pairHessianRowPullback432(A:F)(x u:I)(o:FrameOrder)(z:Z)(i:FrameSlot I):Z→L[ℝ]ℝ:=
  (1/24:ℝ) •
    ((ContinuousLinearMap.apply ℝ ℝ (pairRestrict432 x u (Pi.single i 1))).comp
      ((pairHessian432 (A x u o) (pairRestrict432 x u z)).comp (pairRestrict432 x u)))

theorem pairGradientRowPullbackDeriv432(A:F)(x u:I)(o:FrameOrder)(z:Z)(i:FrameSlot I):
    HasFDerivAt (fun zz:Z=>(1/24:ℝ)*
      pairGradient432 (A x u o) (pairRestrict432 x u zz) (pairRestrict432 x u (Pi.single i 1)))
      (pairHessianRowPullback432 A x u o z i) z:=by
  have hd:HasFDerivAt (fun zz:PairFrame432=>pairGradient432 (A x u o) zz)
      (pairHessian432 (A x u o) (pairRestrict432 x u z)) (pairRestrict432 x u z):=
    pairGradientFixedBankDeriv432 (A x u o) (pairRestrict432 x u z)
  have hc:=hd.comp z (pairRestrict432 x u).hasFDerivAt
  have he:=(ContinuousLinearMap.apply ℝ ℝ (pairRestrict432 x u (Pi.single i 1))).hasFDerivAt.comp z hc
  exact he.const_mul (1/24:ℝ)

set_option maxHeartbeats 2000000 in
theorem actualOldBasedGradientRowDeriv432(A:F)(z:Z)(i:FrameSlot I):
    HasFDerivAt (fun zz:Z=>actualOldBasedFrameGradient432 A zz i)
      (((Fintype.card I:ℝ)^2)⁻¹ •∑x:I,∑u:I,∑o:FrameOrder,pairHessianRowPullback432 A x u o z i) z:=by
  have hd:HasFDerivAt (fun zz:Z=>∑x:I,∑u:I,∑o:FrameOrder,(1/24:ℝ)*
      pairGradient432 (A x u o) (pairRestrict432 x u zz) (pairRestrict432 x u (Pi.single i 1)))
      (∑x:I,∑u:I,∑o:FrameOrder,pairHessianRowPullback432 A x u o z i) z:=by
    apply HasFDerivAt.fun_sum; intro x _
    apply HasFDerivAt.fun_sum; intro u _
    apply HasFDerivAt.fun_sum; intro o _
    exact pairGradientRowPullbackDeriv432 A x u o z i
  have hh:=hd.const_mul ((Fintype.card I:ℝ)^2)⁻¹
  rw [show (fun zz:Z=>actualOldBasedFrameGradient432 A zz i)=_
    by funext zz; exact actualOldBasedGradientRowPullback432 A zz i]
  exact hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedGradientRowDeriv432


/-! Exact native client: ActualOldNativeRawPairHessianRead432 -/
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

/-! Exact native client: ActualOldNativeRawCompletedHessianRead432 -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
def actualOldFrameMatrixMap432(M:Matrix (FrameSlot I) (FrameSlot I) ℝ):Z→L[ℝ]Z:=
  ContinuousLinearMap.pi (fun i=>∑j:FrameSlot I,M i j • ContinuousLinearMap.proj j)
theorem actualOldFrameMatrixMapRead432(M:Matrix (FrameSlot I) (FrameSlot I) ℝ)(z:Z):
    actualOldFrameMatrixMap432 M z=M*ᵥz:=by
  funext i
  simp [actualOldFrameMatrixMap432,Matrix.mulVec,dotProduct]

theorem actualOldFrameCLMRead432(D:Z→L[ℝ]ℝ)(v:Z):
    D v=∑j:FrameSlot I,v j * D (Pi.single j 1):=by
  have hv:v=∑j:FrameSlot I,v j • Pi.single j (1:ℝ):=by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [hv]
  simp

theorem actualOldFrameMatrixMapSingle432(M:Matrix (FrameSlot I) (FrameSlot I) ℝ)(j:FrameSlot I):
    actualOldFrameMatrixMap432 M (Pi.single j 1)=fun i=>M i j:=by
  rw [actualOldFrameMatrixMapRead432]
  funext i
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]

set_option maxHeartbeats 2000000 in
theorem actualOldCompletedHessianRead432(A:F)(z:Z):
    actualOldBasedJacobian432 A z=
      frameP*((Fintype.card I:ℝ) • actualOldBasedObjectiveHessian432 A (frameP*ᵥz))*frameP+(1-frameP):=by
  let P:Matrix (FrameSlot I) (FrameSlot I) ℝ:=frameP
  let Pmap:=actualOldFrameMatrixMap432 P
  let C:=actualOldFrameMatrixMap432 (1-P)
  let G:=fun zz:Z=>actualOldBasedFrameGradient432 A zz
  let H:=fun i:FrameSlot I=>fderiv ℝ (fun zz:Z=>G zz i) (Pmap z)
  have hG(i:FrameSlot I):HasFDerivAt (fun zz:Z=>G zz i) (H i) (Pmap z):=
    (actualOldBasedGradientRowDeriv432 A (Pmap z) i).differentiableAt.hasFDerivAt
  have hPmap:HasFDerivAt Pmap Pmap z:=Pmap.hasFDerivAt
  have hcomp(i:FrameSlot I):HasFDerivAt (fun zz:Z=>G (Pmap zz) i) ((H i).comp Pmap) z:=
    (hG i).comp z hPmap
  have hrow(i:FrameSlot I):HasFDerivAt (fun zz:Z=>actualOldBasedFrameY432 A zz i)
    ((Fintype.card I:ℝ) • ∑k:FrameSlot I,P i k • (H k).comp Pmap+
      (ContinuousLinearMap.proj i).comp C) z:=by
    have hs:HasFDerivAt (fun zz:Z=>∑k:FrameSlot I,P i k*G (Pmap zz) k)
      (∑k:FrameSlot I,P i k • (H k).comp Pmap) z:=by
      apply HasFDerivAt.fun_sum
      intro k _
      exact (hcomp k).const_mul (P i k)
    have hc:=(ContinuousLinearMap.proj i).hasFDerivAt.comp z C.hasFDerivAt
    have hh:=(hs.const_mul (Fintype.card I:ℝ)).add hc
    have he:(fun zz:Z=>actualOldBasedFrameY432 A zz i)=
      (fun zz:Z=>(Fintype.card I:ℝ)*∑k:FrameSlot I,P i k*G (Pmap zz) k + C zz i):=by
      funext zz
      simp [actualOldBasedFrameY432,P,Pmap,C,G,actualOldFrameMatrixMapRead432,Matrix.mulVec,dotProduct]
    rw [he]
    exact hh
  ext i j
  unfold actualOldBasedJacobian432
  have hh:=(hrow i).fderiv
  have hD:HasFDerivAt (fun zz=>actualOldBasedFrameY432 A zz)
      (ContinuousLinearMap.pi (fun i=>((Fintype.card I:ℝ) • ∑k:FrameSlot I,P i k • (H k).comp Pmap+
      (ContinuousLinearMap.proj i).comp C))) z:=hasFDerivAt_pi.mpr hrow
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.pi_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  rw [actualOldFrameMatrixMapSingle432,actualOldFrameMatrixMapSingle432]
  have hH(k:FrameSlot I):H k (fun i=>P i j)=∑l:FrameSlot I,P l j*H k (Pi.single l 1):=
    actualOldFrameCLMRead432 _ _
  simp_rw [hH]
  simp [H,G,Pmap,C,P,actualOldFrameMatrixMapRead432,actualOldBasedObjectiveHessian432,Matrix.mul_apply,Matrix.smul_apply,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompletedHessianRead432

/-! Exact native client: ActualOldNativeRawUniformHessian432 -/
/-! Literal actual completed Hessian has a cardinal-uniform weak radius,
by one fixed pair radius and native normalized pullbacks. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I

theorem pairPullbackHessianSub432(x u:I)(A B:PairRole432→PairRole432→ℝ):
    pairPullbackHessian432 x u (A-B)=pairPullbackHessian432 x u A-pairPullbackHessian432 x u B:=by
  ext i j
  unfold pairPullbackHessian432
  simp only [Matrix.sub_apply,Pi.sub_apply,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro q _
  split <;> simp_all
theorem pairSumHessianSub432(A B:I→I→FrameOrder→PairRole432→PairRole432→ℝ):
    pairSumHessian432 (A-B)=pairSumHessian432 A-pairSumHessian432 B:=by
  simp [pairSumHessian432,Pi.sub_apply,pairPullbackHessianSub432,Finset.sum_sub_distrib,smul_sub]

theorem pairRestrictNorm432(x u:I)(z:Z):
    ‖pairRestrict432 x u z‖≤‖z‖:=by
  rw [pairRestrictRead432,Prod.norm_def,max_le_iff]
  constructor <;> apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr <;> intro a
  · exact norm_le_pi_norm z (x,a)
  · exact norm_le_pi_norm z (u,a)

theorem actualOldNativeBasedHessianUniformFromPairRadius432
    (r:ℝ)(hr:0<r)
    (hpair:∀A:PairBank432,∀z:PairFrame432,
      ‖A-(fun i j=>(1:Mat2) i j)‖<r→‖z‖<r→
      ∀p q,|pairHessianEntries432 A z p q-pairHessianEntries432 (fun i j=>(1:Mat2) i j) 0 p q|≤1/576)
    (A:F)(z:Z)(hA:‖A-actualOldBasedFlatBank432 (I:=I)‖<r)(hz:‖z‖<r/2):
    ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2:=by
  let P:Matrix (FrameSlot I) (FrameSlot I) ℝ:=frameP
  let G:=fun x u o=>pairHessianEntries432 (A x u o) (pairRestrict432 x u (P*ᵥz))
  let G0:=fun (_ _:I) (_:FrameOrder)=>pairHessianEntries432 (fun i j=>(1:Mat2) i j) 0
  have hPz:‖P*ᵥz‖<r:=by
    have hh:=Matrix.linfty_opNorm_mulVec P z
    have hP:=actualOldNativeFramePNorm432 (I:=I)
    exact hh.trans_lt ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_lt (by linarith))
  have hdiff:∀x u o p q,|(G-G0) x u o p q|≤(1/576:ℝ):=by
    intro x u o p q
    apply hpair
    · have h1:∀x:I,‖(A-actualOldBasedFlatBank432 (I:=I)) x‖<r:=
        (@pi_norm_lt_iff I (fun _=>I→FrameOrder→Fin 2→Fin 2→ℂ) _ (fun _=>inferInstance)
            (A-actualOldBasedFlatBank432 (I:=I)) r hr).mp hA
      have h2:∀u:I,‖(A-actualOldBasedFlatBank432 (I:=I)) x u‖<r:=(pi_norm_lt_iff hr).mp (h1 x)
      have h3:∀o:FrameOrder,‖(A-actualOldBasedFlatBank432 (I:=I)) x u o‖<r:=(pi_norm_lt_iff hr).mp (h2 u)
      exact h3 o
    · exact (pairRestrictNorm432 x u (P*ᵥz)).trans_lt hPz
  have hbudget:=actualOldNativeFrameProjectionBudget432 (G-G0) (1/576:ℝ) (by norm_num) hdiff
  rw [←actualOldBasedFlatJacobianEqH0432,actualOldCompletedHessianRead432,actualOldCompletedHessianRead432,
    actualOldBasedObjectiveHessianRead432,actualOldBasedObjectiveHessianRead432]
  have h0:(fun x u o=>pairHessianEntries432 (actualOldBasedFlatBank432 (I:=I) x u o)
      (pairRestrict432 x u (frameP*ᵥ(0:Z))))=G0:=by
    funext x u o
    rw [Matrix.mulVec_zero,map_zero]
    rfl
  rw [h0]
  change ‖P*((Fintype.card I:ℝ) • pairSumHessian432 G)*P+(1-P)-
      (P*((Fintype.card I:ℝ) • pairSumHessian432 G0)*P+(1-P))‖≤1/2
  rw [show P*((Fintype.card I:ℝ) • pairSumHessian432 G)*P+(1-P)-
      (P*((Fintype.card I:ℝ) • pairSumHessian432 G0)*P+(1-P))=
      P*((Fintype.card I:ℝ) • pairSumHessian432 (G-G0))*P by
      rw [pairSumHessianSub432,smul_sub,Matrix.mul_sub,Matrix.sub_mul]
      abel]
  exact hbudget.trans (by norm_num)

theorem actualOldNativeBasedUniformThreshold432:
    ∃ρ:ℝ,0<ρ ∧ ∀(I:Type)[Fintype I][Nonempty I][DecidableEq I]
      (A:ActualOldBasedMatrixBank432 I)(z:FrameVec I),
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2:=by
  obtain ⟨r,hr,hpair⟩:=pairHessianRadius432 (1/576) (by norm_num)
  refine ⟨r/2,by positivity,?_⟩
  intro I _ _ _ A z hA hz
  exact actualOldNativeBasedHessianUniformFromPairRadius432 r hr hpair A z (hA.trans (by linarith)) hz
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeBasedUniformThreshold432

/-! Exact native client: OriginalActualFrameClusterPrice851 -/

/-! Actual global rooted frame pair minimizer supplies a quaternion
cluster. First the averaged squared pair bound uses the true compact
chord triangle; then one true site has its full row close. This is
not yet a pointwise sup conclusion from an average alone. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairPathCompatibility851 ActualPredictorTrueMean851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][Fintype J]

omit [Fintype I] [Nonempty I] [Fintype J] in theorem pairChordBound (W:I→I→J→SU2)(h:I→SU2)(i j:I)(o:J):
    chord (h i*(h j)⁻¹)≤chord (h i*W i j o*(h j)⁻¹)+chord (W i j o):=by
  have hprod:h i*(h j)⁻¹=(h i*W i j o*(h j)⁻¹)*(h j*(W i j o)⁻¹*(h j)⁻¹):=by group
  calc
    _≤chord (h i*W i j o*(h j)⁻¹)+chord (h j*(W i j o)⁻¹*(h j)⁻¹):=by
      conv_lhs=>rw [hprod]
      exact nativeChordMul _ _
    _=_:=by rw [chordConj,chordInv]

omit [Fintype I] [Nonempty I] in theorem pairSquaredBound (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (h:I→SU2)(δ:ℝ)(hδ:0≤δ)(hW:∀i j o,chord (W i j o)≤δ)(i j:I):
    chord (h i*(h j)⁻¹)^2≤2*pairCost W w h i j+2*δ^2:=by
  have h0:0≤chord (h i*(h j)⁻¹):=Real.sqrt_nonneg _
  have hpoint:∀o:J,chord (h i*(h j)⁻¹)^2≤2*chord (h i*W i j o*(h j)⁻¹)^2+2*δ^2:=by
    intro o
    have hb:= (pairChordBound W h i j o).trans (add_le_add (le_refl _) (hW i j o))
    have hp:0≤chord (h i*W i j o*(h j)⁻¹):=Real.sqrt_nonneg _
    have hh:chord (h i*(h j)⁻¹)^2≤(chord (h i*W i j o*(h j)⁻¹)+δ)^2:=
      (sq_le_sq₀ h0 (add_nonneg hp hδ)).mpr hb
    nlinarith [sq_nonneg (chord (h i*W i j o*(h j)⁻¹)-δ)]
  calc
    _=∑ o:J,w o*chord (h i*(h j)⁻¹)^2:=by rw [←Finset.sum_mul,hs,one_mul]
    _≤∑ o:J,w o*(2*chord (h i*W i j o*(h j)⁻¹)^2+2*δ^2):=
      Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left (hpoint o) (hw o))
    _=_:=by
      unfold pairCost
      simp_rw [mul_add,Finset.sum_add_distrib]
      rw [←Finset.sum_mul,hs,one_mul,Finset.mul_sum]
      apply congrArg (fun x:ℝ=>x+2*δ^2)
      apply Finset.sum_congr rfl;intro o _;ring

omit [Nonempty I] in theorem flatTrialCost (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (δ:ℝ)(hδ:0≤δ)(hW:∀i j o,chord (W i j o)≤δ):
    totalCost W w (fun _=>1)≤(Fintype.card I:ℝ)^2*δ^2:=by
  unfold totalCost pairCost
  simp only [one_mul,inv_one,mul_one]
  calc
    _≤∑i:I,∑j:I,∑o:J,w o*δ^2:=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      apply Finset.sum_le_sum;intro o _
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.sqrt_nonneg _) hδ).mpr (hW i j o)) (hw o)
    _=_:=by
      have hinner:(∑o:J,w o*δ^2)=δ^2:=by rw [←Finset.sum_mul,hs,one_mul]
      simp_rw [hinner]
      simp [nsmul_eq_mul]
      ring

omit [Nonempty I] in theorem actualGlobalPairBound (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (δ:ℝ)(hδ:0≤δ)(hW:∀i j o,chord (W i j o)≤δ)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g):
    (∑i:I,∑j:I,chord (h i*(h j)⁻¹)^2)≤4*(Fintype.card I:ℝ)^2*δ^2:=by
  have hc:totalCost W w h≤(Fintype.card I:ℝ)^2*δ^2:=(hmin _).trans (flatTrialCost W w hw hs δ hδ hW)
  calc
    _≤∑i:I,∑j:I,(2*pairCost W w h i j+2*δ^2):=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      exact pairSquaredBound W w hw hs h δ hδ hW i j
    _=2*totalCost W w h+2*(Fintype.card I:ℝ)^2*δ^2:=by
      unfold totalCost
      simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      rw [Fintype.card]
      ring
    _≤_:=by linarith

theorem actualClusterRoot (h:I→SU2)(δ:ℝ)
    (hb:(∑i:I,∑j:I,chord (h i*(h j)⁻¹)^2)≤4*(Fintype.card I:ℝ)^2*δ^2):
    ∃ x0:I, (∑j:I,chord (h x0*(h j)⁻¹)^2)≤4*(Fintype.card I:ℝ)*δ^2:=by
  by_contra! hn
  have hs:(∑i:I,4*(Fintype.card I:ℝ)*δ^2)<∑i:I,∑j:I,chord (h i*(h j)⁻¹)^2:=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>hn i)
  have he:(∑i:I,4*(Fintype.card I:ℝ)*δ^2)=4*(Fintype.card I:ℝ)^2*δ^2:=by
    rw [Finset.sum_const,nsmul_eq_mul,Fintype.card]
    ring
  rw [he] at hs
  linarith

def siteMean (h:I→SU2):QSpace:=actualAvg h (fun _=>(Fintype.card I:ℝ)⁻¹)

theorem actualClusterMean (h:I→SU2)(x0:I)(δ:ℝ)(hδ:0≤δ)
    (hb:(∑j:I,chord (h x0*(h j)⁻¹)^2)≤4*(Fintype.card I:ℝ)*δ^2):
    ‖siteMean h-qvec (h x0)‖≤2*δ:=by
  let p:ℝ:=Fintype.card I
  have hp:0<p:=by dsimp [p];exact_mod_cast Fintype.card_pos
  have hsum:(∑i:I,p⁻¹)=1:=by rw [Finset.sum_const,nsmul_eq_mul];exact mul_inv_cancel₀ hp.ne'
  have he:siteMean h-qvec (h x0)=∑i:I,p⁻¹ • (qvec (h i)-qvec (h x0)):=by
    unfold siteMean actualAvg
    change (∑ i:I,p⁻¹ • qvec (h i))-qvec (h x0)=_
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hsum,one_smul]
  rw [he]
  have hdist:∀i:I,‖qvec (h i)-qvec (h x0)‖=chord (h x0*(h i)⁻¹):=by
    intro i
    rw [relativeChordEuclidean]
    have hh:(h i*(h x0)⁻¹)⁻¹=h x0*(h i)⁻¹:=by group
    rw [←hh,chordInv]
  have hCS:(∑i:I,chord (h x0*(h i)⁻¹))^2≤p*∑i:I,chord (h x0*(h i)⁻¹)^2:=by
    simpa [p] using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i:I=>chord (h x0*(h i)⁻¹)))
  have hs1:0≤∑i:I,chord (h x0*(h i)⁻¹):=Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _
  have hb':(∑i:I,chord (h x0*(h i)⁻¹))^2≤(2*p*δ)^2:=by
    calc
      _≤p*∑i:I,chord (h x0*(h i)⁻¹)^2:=hCS
      _≤p*(4*p*δ^2):=mul_le_mul_of_nonneg_left hb hp.le
      _=_:=by ring
  have hs2:∑i:I,chord (h x0*(h i)⁻¹)≤2*p*δ:=(sq_le_sq₀ hs1 (by positivity)).mp hb'
  calc
    _≤∑i:I,‖p⁻¹ • (qvec (h i)-qvec (h x0))‖:=norm_sum_le _ _
    _=p⁻¹*∑i:I,chord (h x0*(h i)⁻¹):=by
      simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),hdist]
      rw [Finset.mul_sum]
    _≤p⁻¹*(2*p*δ):=mul_le_mul_of_nonneg_left hs2 (inv_nonneg.mpr hp.le)
    _=_:=by field_simp

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.pairSquaredBound
#print axioms XuGap.ActualFrameRowMinimizer851.actualGlobalPairBound
#print axioms XuGap.ActualFrameRowMinimizer851.actualClusterRoot
#print axioms XuGap.ActualFrameRowMinimizer851.actualClusterMean

/-! Exact native client: OriginalActualFrameSupCluster851 -/

/-! Genuine pointwise compact frame cluster on the original protected
pair minimum. The averaged pair estimate alone is insufficient; use
the actual frozen one-site normalized quaternion mean, including its
self endpoint. No external near-point condition on the minimizer. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairPathCompatibility851 ActualPredictorTrueMean851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][Fintype J]

def rowWeight (w:J→ℝ)(z:I×J):ℝ:=(Fintype.card I:ℝ)⁻¹*w z.2
def rowTarget (W:I→I→J→SU2)(h:I→SU2)(i:I)(z:I×J):SU2:=h z.1*(W i z.1 z.2)⁻¹
def rowMean (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i:I):QSpace:=
  actualAvg (rowTarget W h i) (rowWeight w)

theorem rowWeightSum (w:J→ℝ)(hs:∑o,w o=1):∑z:I×J,rowWeight w z=1:=by
  unfold rowWeight
  rw [Fintype.sum_prod_type]
  calc
    _=∑ i:I,(Fintype.card I:ℝ)⁻¹:=by
      apply Finset.sum_congr rfl
      intro i _
      change (∑o:J,(Fintype.card I:ℝ)⁻¹*w o)=(Fintype.card I:ℝ)⁻¹
      rw [←Finset.mul_sum,hs,mul_one]
    _=_:=by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_inv_cancel₀
      exact_mod_cast Fintype.card_ne_zero

omit [Nonempty I] in theorem rowObjectiveRead (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i:I)(q:SU2):
    actualObjective (rowTarget W h i) (rowWeight w) q=(Fintype.card I:ℝ)⁻¹*frozenRow W w h i q:=by
  unfold actualObjective rowTarget rowWeight frozenRow
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro o _
  have he:q*(h j*(W i j o)⁻¹)⁻¹=q*W i j o*(h j)⁻¹:=by group
  rw [he];ring

theorem rowMeanNear (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (h:I→SU2)(i:I)(δ:ℝ)(_hδ:0≤δ)(hW:∀i j o,chord (W i j o)≤δ):
    ‖rowMean W w h i-siteMean h‖≤δ:=by
  have hp:0≤(Fintype.card I:ℝ)⁻¹:=by positivity
  have hsite:siteMean h=∑z:I×J,rowWeight w z • qvec (h z.1):=by
    unfold siteMean actualAvg rowWeight
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro j _
    simp only [←Finset.sum_smul,←Finset.mul_sum,hs,mul_one]
  rw [hsite]
  unfold rowMean actualAvg
  rw [←Finset.sum_sub_distrib]
  simp_rw [←smul_sub]
  calc
    _≤∑z:I×J,‖rowWeight w z • (qvec (rowTarget W h i z)-qvec (h z.1))‖:=norm_sum_le _ _
    _≤∑z:I×J,rowWeight w z*δ:=by
      apply Finset.sum_le_sum;intro z _
      have hz:0≤rowWeight w z:=mul_nonneg hp (hw z.2)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz,relativeChordEuclidean]
      apply mul_le_mul_of_nonneg_left _ hz
      unfold rowTarget
      rw [chordConj,chordInv]
      exact hW i z.1 z.2
    _=_:=by rw [←Finset.sum_mul,rowWeightSum w hs,one_mul]

omit [Nonempty I] in theorem rowMeanNonzero (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i x0:I)(δ:ℝ)
    (hδ:3*δ<1)(hnear:‖rowMean W w h i-qvec (h x0)‖≤3*δ):
    rowMean W w h i≠0:=by
  intro hz
  rw [hz,zero_sub,norm_neg,qvecNorm] at hnear
  linarith

theorem actualRowPointwiseCluster [DecidableEq I]
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)
    (δ:ℝ)(hδ:0≤δ)(hsmall:3*δ<1)(hW:∀i j o,chord (W i j o)≤δ):
    ∃x0:I,∀i:I,chord (h i*(h x0)⁻¹)≤6*δ:=by
  obtain ⟨x0,hroot⟩:=actualClusterRoot h δ (actualGlobalPairBound W w hw hs δ hδ hW h hmin)
  have hmean:=actualClusterMean h x0 δ hδ hroot
  refine ⟨x0,?_⟩
  intro i
  have hnear:‖rowMean W w h i-qvec (h x0)‖≤3*δ:=by
    have he:rowMean W w h i-qvec (h x0)=
      (rowMean W w h i-siteMean h)+(siteMean h-qvec (h x0)):=by abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith [rowMeanNear W w hw hs h i δ hδ hW,hmean])
  have hn:=rowMeanNonzero W w h i x0 δ hsmall hnear
  let X:=rowTarget W h i
  let ω:=rowWeight (I:=I) w
  let A:=actualAvg X ω
  have hnA:A≠0:=hn
  let q:=normalizedGroup A hnA
  have hminrow:=actualGlobalMinRow W w rev hWrev hwrev hself hw h hmin i q
  have hobj:actualObjective X ω (h i)≤actualObjective X ω q:=by
    dsimp [X,ω]
    rw [rowObjectiveRead,rowObjectiveRead]
    exact mul_le_mul_of_nonneg_left hminrow (by positivity)
  have hun:=actualUniqueMean X ω (rowWeightSum w hs) hnA (h i)
  have he:h i=q:=hun.2 (le_antisymm hobj hun.1)
  rw [←relativeChordEuclidean,he]
  have hnorm:‖qvec q-A‖≤‖qvec (h x0)-A‖:=normalizedNearest A hnA (h x0)
  have hnearA:‖A-qvec (h x0)‖≤3*δ:=hnear
  calc
    _=‖(qvec q-A)+(A-qvec (h x0))‖:=by congr 1;abel
    _≤‖qvec q-A‖+‖A-qvec (h x0)‖:=norm_add_le _ _
    _≤6*δ:=by rw [norm_sub_rev (qvec (h x0)) A] at hnorm;linarith

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.rowWeightSum
#print axioms XuGap.ActualFrameRowMinimizer851.rowObjectiveRead
#print axioms XuGap.ActualFrameRowMinimizer851.rowMeanNear
#print axioms XuGap.ActualFrameRowMinimizer851.actualRowPointwiseCluster

/-! Exact native client: ActualOldNativeRawUniformAngleCap432 -/

/-! Common-left angular minimization has a cardinality-independent pointwise cap:
one component costs no more than the average, then the same common-left
group element transports every component. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I]

theorem actualOldNativeChordLeAngle432(u:SU2):chord u≤angle u:=by
  have hθ0:0≤angle u:=Real.arccos_nonneg _
  have hθπ:angle u≤Real.pi:=Real.arccos_le_pi _
  have hs0:0≤Real.sin (angle u/2):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs:chord u=2*Real.sin (angle u/2):=by
    have hch:=chord_sq u
    rw [←nativeAngleCos u] at hch
    have hh:=Real.cos_two_mul (angle u/2)
    rw [show 2*(angle u/2)=angle u by ring] at hh
    have hc0:0≤chord u:=Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hc0 (by positivity : 0≤2*Real.sin (angle u/2))).mp
    nlinarith [Real.sin_sq_add_cos_sq (angle u/2)]
  rw [hs]
  linarith [Real.sin_le (show 0≤angle u/2 by positivity)]

theorem actualOldNativeMeanAngleMinUniform432(h:I→SU2)(c:SU2)(ε:ℝ)(hε:0≤ε)
    (hweak:∀i,chord (h i)≤ε)
    (hc:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q):
    ∀i,angle (c*h i)≤(Real.pi/2)*(Real.pi/2+2)*ε:=by
  let d:ℝ:=(Real.pi/2)*ε
  have hd:0≤d:=by unfold d; positivity
  have htrial:actualOldCompactMeanAngleCost432 h 1≤(Fintype.card I:ℝ)*d^2:=by
    unfold actualOldCompactMeanAngleCost432
    calc
      _≤∑i:I,d^2:=by
        apply Finset.sum_le_sum
        intro i _
        rw [one_mul]
        apply (sq_le_sq₀ (Real.arccos_nonneg _) hd).2
        exact (actualOldCompactAngleLeChord432 _).trans (mul_le_mul_of_nonneg_left (hweak i) (by positivity))
      _=_:=by simp
  have hex:∃j:I,angle (c*h j)≤d:=by
    by_contra hn
    push_neg at hn
    have hj:(∑i:I,d^2)<∑i:I,(angle (c*h i))^2:=by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.univ_nonempty
      · intro i _
        exact (sq_lt_sq₀ hd (Real.arccos_nonneg _)).2 (hn i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hj
    exact (not_lt_of_ge ((hc 1).trans htrial)) hj
  obtain ⟨j,hj⟩:=hex
  have hcc:chord c≤d+ε:=by
    have hmul:=nativeChordMul (c*h j) (h j)⁻¹
    rw [show c*h j*(h j)⁻¹=c by group,chordInv] at hmul
    exact hmul.trans (add_le_add ((actualOldNativeChordLeAngle432 _).trans hj) (hweak j))
  intro i
  have hhi:chord (c*h i)≤d+ε+ε:=(nativeChordMul c (h i)).trans (add_le_add hcc (hweak i))
  have hh:=(actualOldCompactAngleLeChord432 (c*h i)).trans (mul_le_mul_of_nonneg_left hhi (by positivity))
  unfold d at hh
  exact hh.trans_eq (by ring)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMeanAngleMinUniform432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
theorem actualOldNativeRootedMinUniformChord432
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)(r:I)(hr:h r=1)
    (ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)(hW:∀i j o,chord (W i j o)≤ε):
    ∀i,chord (h i)≤12*ε:=by
  obtain ⟨x0,hx⟩:=actualRowPointwiseCluster W w hw hs rev hWrev hwrev hself h hmin ε hε hsmall hW
  have hroot:=hx r
  rw [hr,one_mul,chordInv] at hroot
  intro i
  have hh:=nativeChordMul (h i*(h x0)⁻¹) (h x0)
  rw [show (h i*(h x0)⁻¹)*(h x0)=h i by group] at hh
  linarith [hx i]

theorem actualOldNativeRootedMinUniformAngle432
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)(r:I)(hr:h r=1)
    (ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)(hW:∀i j o,chord (W i j o)≤ε)
    (c:SU2)(hc:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q):
    ∀i,angle (c*h i)≤(Real.pi/2)*(Real.pi/2+2)*(12*ε):=
  actualOldNativeMeanAngleMinUniform432 h c (12*ε) (by positivity)
    (actualOldNativeRootedMinUniformChord432 W w hw hs rev hWrev hwrev hself h hmin r hr ε hε hsmall hW) hc
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeRootedMinUniformChord432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeRootedMinUniformAngle432

/-! Exact native client: ActualOldNativeRawUniformStationary432 -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
def actualOldNativeUniformLogBound432(ε:ℝ):ℝ:=(Real.pi/2)*(Real.pi/2+2)*(12*ε)
theorem actualOldNativeUniformLogBoundNonneg432(ε:ℝ)(hε:0≤ε):
    0≤actualOldNativeUniformLogBound432 ε:=by unfold actualOldNativeUniformLogBound432; positivity

theorem actualOldNativeUniformStationaryFromRooted432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)
    (hBsmall:actualOldNativeUniformLogBound432 ε<Real.pi)(r0:I)
    (rev:FrameOrder≃FrameOrder)
    (hRev:∀i j o,actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) j i (rev o)=
      (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)⁻¹)
    (hSelf:∀i o,actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i i o=1)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (h:I→SU2)(hr:h r0=1)
    (hmin:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
       (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
       (fun _=>1/24) q):
    ∃c:SU2,∃z:FrameVec I,
      (∀i,actualFrameExpGroup (fun d=>z (i,d))=c*h i)∧
      (∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 ε)∧
      actualFrameY U (actualOrderedFrameTable r lift σ) 0 z=0:=by
  let W:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)
  obtain ⟨c,hangle⟩:=actualOldCompactMeanAngleMinExists432 h
  have hw:∀o:FrameOrder,0≤(1/24:ℝ):=fun _=>by norm_num
  have hs:(∑o:FrameOrder,(1/24:ℝ))=1:=by norm_num [FrameOrder,Fintype.card_perm]
  have hbound:=actualOldNativeRootedMinUniformAngle432 W (fun _=>1/24) hw hs rev hRev (fun _=>rfl) hSelf
    h hmin r0 hr ε hε hsmall hW c hangle
  let f:=fun i:I=>c*h i
  have hfangle:∀i,angle (f i)≤actualOldNativeUniformLogBound432 ε:=hbound
  have hfsmall:∀i,chord (f i)<2:=fun i=>actualOldCompactChordLtTwoFromAngle432 _
    ((hfangle i).trans_lt hBsmall)
  let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (f p.1) p.2
  have hexp:∀i,actualFrameExpGroup (fun d=>z (i,d))=f i:=fun i=>
    actualOldCompactLogExp432 (f i) (hfsmall i)
  have hz:∀d:Fin 3,∑i:I,z (i,d)=0:=fun d=>
    actualOldCompactMeanAngleZero432 h c hangle hfsmall d
  have hzmin:∀h':I→SU2,totalCost W (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun d=>z (i,d)))≤totalCost W (fun _=>1/24) h':=by
    intro h'
    rw [show (fun i=>actualFrameExpGroup (fun d=>z (i,d)))=f from funext hexp]
    exact (actualOldCompactCostCommonLeft432 W (fun _=>1/24) h c).le.trans (hmin h')
  refine ⟨c,z,hexp,fun p=>(actualOldCompactLogCoordLeAngle432 (f p.1) (hfsmall p.1) p.2).trans (hfangle p.1),?_⟩
  exact actualOldCompactMinStationaryFromLogs432 U r lift σ z hzmin hz
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeUniformStationaryFromRooted432

/-! Exact native client: ActualOldNativeRawUniformRootedUnique432 -/

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
theorem actualOldNativeBasedRootedUniformUnique432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (r0:I)(ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)
    (hBsmall:actualOldNativeUniformLogBound432 ε<Real.pi)
    (rev:FrameOrder≃FrameOrder)
    (hRev:∀i j o,actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) j i (rev o)=
      (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)⁻¹)
    (hSelf:∀i o,actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i i o=1)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (s:Set (FrameVec I))(hs:Convex ℝ s)
    (hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 ε)→z∈s)
    (hH:∀z∈s,‖actualFrameJacobian U (actualOrderedFrameTable r lift σ) 0 z-frameH0‖≤(1/2:ℝ))
    (h k:I→SU2)(hr:h r0=1)(kr:k r0=1)
    (hh:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) q)
    (hk:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) k≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) q):h=k:=by
  obtain ⟨c,z,hz,hzB,hzY⟩:=actualOldNativeUniformStationaryFromRooted432 U r lift σ ε hε hsmall hBsmall
    r0 rev hRev hSelf hW h hr hh
  obtain ⟨d,w,hw,hwB,hwY⟩:=actualOldNativeUniformStationaryFromRooted432 U r lift σ ε hε hsmall hBsmall
    r0 rev hRev hSelf hW k kr hk
  have hzEq:z=w:=actualOldFrameWeakStationaryUnique432 U (actualOrderedFrameTable r lift σ) 0
    s hs hH z w (hbox z hzB) (hbox w hwB) (hzY.trans hwY.symm)
  have hcd:c=d:=by
    have h1:=hz r0
    have h2:=hw r0
    rw [hr,mul_one,hzEq] at h1
    rw [kr,mul_one] at h2
    exact h1.symm.trans h2
  funext i
  have h1:=hz i
  have h2:=hw i
  rw [hzEq,hcd] at h1
  exact mul_left_cancel (h1.symm.trans h2)

theorem actualOldNativeUniformThresholdChoose432:
    ∃ρ ε0:ℝ,0<ρ∧0<ε0∧
      (∀ε:ℝ,0≤ε→ε≤ε0→3*ε<1∧ε<ρ∧actualOldNativeUniformLogBound432 ε<ρ∧
        actualOldNativeUniformLogBound432 ε<Real.pi)∧
      (∀(I:Type)[Fintype I][Nonempty I][DecidableEq I]
      (A:ActualOldBasedMatrixBank432 I)(z:FrameVec I),
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2):=by
  obtain ⟨ρ,hρ,hcap⟩:=actualOldNativeBasedUniformThreshold432
  let c:=actualOldNativeUniformLogBound432 1
  have hc:0≤c:=actualOldNativeUniformLogBoundNonneg432 1 (by norm_num)
  let μ:=min (min ρ Real.pi) (1/3)
  have hμ:0<μ:=lt_min (lt_min hρ Real.pi_pos) (by norm_num)
  let ε0:=μ/(2*(1+c))
  have he0:0<ε0:=by unfold ε0; positivity
  refine ⟨ρ,ε0,hρ,he0,?_,hcap⟩
  intro ε hε he
  have hh:(2*(1+c))*ε0=μ:=by unfold ε0; field_simp
  have hm:=mul_le_mul_of_nonneg_left he (show 0≤2*(1+c) by positivity)
  rw [hh] at hm
  have h1:ε<μ:=by nlinarith [mul_nonneg hc hε]
  have hB:actualOldNativeUniformLogBound432 ε<μ:=by
    rw [show actualOldNativeUniformLogBound432 ε=c*ε by unfold c actualOldNativeUniformLogBound432;ring]
    nlinarith [mul_nonneg hc hε]
  have hμρ:μ≤ρ:=(min_le_left _ _).trans (min_le_left _ _)
  have hμπ:μ≤Real.pi:=(min_le_left _ _).trans (min_le_right _ _)
  have hμ1:μ≤1/3:=min_le_right _ _
  exact ⟨by linarith [h1.trans_le hμ1],h1.trans_le hμρ,hB.trans_le hμρ,hB.trans_le hμπ⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBasedRootedUniformUnique432
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformThresholdChoose432

/-! Exact native client: ActualOldNativeRawUniformThresholdSpec432 -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
def actualOldNativeUniformRho432:ℝ:=Classical.choose actualOldNativeUniformThresholdChoose432
def actualOldNativeUniformDeltaF432:ℝ:=Classical.choose (Classical.choose_spec actualOldNativeUniformThresholdChoose432)
theorem actualOldNativeUniformThresholdSpec432:
    0<actualOldNativeUniformRho432∧0<actualOldNativeUniformDeltaF432∧
      (∀ε:ℝ,0≤ε→ε≤actualOldNativeUniformDeltaF432→3*ε<1∧ε<actualOldNativeUniformRho432∧
        actualOldNativeUniformLogBound432 ε<actualOldNativeUniformRho432∧
        actualOldNativeUniformLogBound432 ε<Real.pi)∧
      (∀(I:Type)[Fintype I][Nonempty I][DecidableEq I]
      (A:ActualOldBasedMatrixBank432 I)(z:FrameVec I),
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<actualOldNativeUniformRho432→‖z‖<actualOldNativeUniformRho432→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2):=
  Classical.choose_spec (Classical.choose_spec actualOldNativeUniformThresholdChoose432)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformThresholdSpec432

/-! Exact native client: ActualOldNativeRawBasedPhysicalBankNorm432 -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairPathCompatibility851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldCompactFundEntryFromChord432(u:SU2)(i j:Fin 2):
    ‖fundamental u i j-(1:Mat2) i j‖≤chord u:=by
  have hu:=physicalUnitNorm u
  have hc:=chord_sq u
  have h1:‖fundamental u 0 0-1‖≤chord u:=by
    have hs:‖fundamental u 0 0-1‖^2≤chord u^2:=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [Complex.sub_re,Complex.sub_im]
      nlinarith [sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
    simpa only [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq hs (Real.sqrt_nonneg _)
  have h2:‖fundamental u 0 1‖≤chord u:=by
    have hs:‖fundamental u 0 1‖^2≤chord u^2:=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      nlinarith [sq_nonneg ((fundamental u 0 0).re-1),sq_nonneg (fundamental u 0 0).im]
    simpa only [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq hs (Real.sqrt_nonneg _)
  have hf:=fundamental_form u
  fin_cases i <;> fin_cases j
  · simpa using h1
  · simpa using h2
  · change ‖fundamental u 1 0-(1:Mat2) 1 0‖≤chord u
    have h3:=congrArg (fun A:Mat2=>A 1 0) hf
    rw [show fundamental u 1 0= -star (fundamental u 0 1) from h3]
    simpa using h2
  · change ‖fundamental u 1 1-(1:Mat2) 1 1‖≤chord u
    have h3:=congrArg (fun A:Mat2=>A 1 1) hf
    rw [show fundamental u 1 1= star (fundamental u 0 0) from h3]
    rw [show (1:Mat2) 1 1=1 by simp]
    change ‖(starRingEnd ℂ) (fundamental u 0 0)-1‖≤chord u
    have hh:=Complex.norm_conj (fundamental u 0 0-1)
    simp only [map_sub,map_one] at hh
    exact hh.trans_le h1

variable {n:ℕ}[NeZero n]
theorem actualOldBasedPhysicalPairEntry432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder):
    fundamental (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) x u o)=
      actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o:=by
  unfold actualOldOrderedCompactBasedPair432 actualFramePairMatrix
  simp only [fund_mul,actualFramePathGroupRead432]

theorem actualOldBasedPhysicalBankNorm432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(ε:ℝ)(hε:0≤ε)
    (hW:∀x u o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) x u o)≤ε):
    ‖(fun x u o i j=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o i j)-
      actualOldBasedFlatBank432 (I:=I)‖≤ε:=by
  simp only [pi_norm_le_iff_of_nonneg hε,Pi.sub_apply,actualOldBasedFlatBank432]
  intro x u o i j
  rw [←actualOldBasedPhysicalPairEntry432]
  exact (actualOldCompactFundEntryFromChord432 _ i j).trans (hW x u o)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedPhysicalBankNorm432

/-! Exact native client: ActualOldNativeRawPairReverse432 -/

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 800000
def actualOldNativeRawReverseOrderEquiv432:FrameOrder≃FrameOrder where
  toFun:=actualReverseOrder
  invFun:=actualReverseOrder
  left_inv:=by intro p;ext i;fin_cases i <;> simp [actualReverseOrder]
  right_inv:=by intro p;ext i;fin_cases i <;> simp [actualReverseOrder]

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

/-- Reverse the SAME ordered raw list, not a chosen alternate periodic path. -/
theorem actualOldNativeSharedRawPairReverse432(U:Config N.val)(y:Site M.val)(i j:I)(o:FrameOrder):
    rawPair432 G U y j i (actualOldNativeRawReverseOrderEquiv432 o)=(rawPair432 G U y i j o)⁻¹:=by
  let W:=actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)
  let C:=actualOrderedFrameRouteCertificate (fineCenter step.L step.hL hNM y) T.lift (T.order y)
  change signedTransport U (W.site j) (W.pair j i (actualOldNativeRawReverseOrderEquiv432 o))=
    (signedTransport U (W.site i) (W.pair i j o))⁻¹
  have hrev:actualOldNativeRawReverseOrderEquiv432 o=C.reversePair o:=rfl
  rw [hrev,C.reversePaths,←C.pairEnds i j o,actualGaugeReverseTransport]

theorem actualOldNativeSharedRawPairSelf432(U:Config N.val)(y:Site M.val)(i:I)(o:FrameOrder):
    rawPair432 G U y i i o=1:=by
  change signedTransport U _ (actualOrderedLiftRoute o (T.lift i-T.lift i))=1
  rw [sub_self,actualOrderedRouteSelf]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawPairReverse432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawPairSelf432

/-! Exact native client: ActualOldNativeRawSiteOKUniformUnique432 -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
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
set_option maxHeartbeats 1500000 in
theorem actualOldNativeSharedRawRootedUniformUnique432(U:Config N.val)(y:Site M.val)(σ:FrameOrder)
    (ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤ε)
    (hsmall:3*ε<1)(hBsmall:actualOldNativeUniformLogBound432 ε<Real.pi)
    (s:Set (FrameVec I))(hs:Convex ℝ s)
    (hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 ε)→z∈s)
    (hH:∀z∈s,‖actualFrameJacobian U (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) 0 z-frameH0‖≤(1/2:ℝ))
    (h k:I→SU2)(hr:h T.r0=1)(kr:k T.r0=1)
    (hh:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)
    (hk:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q):h=k:=by
  let P:=fun i:I=>rawRoot432 G U y i σ
  let hB:=fun i:I=>h i*(P i)⁻¹
  let kB:=fun i:I=>k i*(P i)⁻¹
  have hRoot:P T.r0=1:=actualOldNativeSharedRawRootTransportOne432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y σ
  have hrB:hB T.r0=1:=by simp [hB,hr,hRoot]
  have krB:kB T.r0=1:=by simp [kB,kr,hRoot]
  let Wb:=actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ)
  have hCost:∀f:I→SU2,totalCost Wb (fun _=>1/24) (fun i=>f i*(P i)⁻¹)=
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) f:=
    actualOldNativeRawBasedCost432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y σ
  have hb:∀f:I→SU2,totalCost Wb (fun _=>1/24) hB≤totalCost Wb (fun _=>1/24) f:=by
    intro f
    let fR:=fun i:I=>f i*P i
    have he:(fun i=>fR i*(P i)⁻¹)=f:=by funext i; simp [fR]
    calc
      totalCost Wb (fun _=>1/24) hB=totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h:=hCost h
      _≤totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) fR:=hh fR
      _=totalCost Wb (fun _=>1/24) f:=by
        exact (hCost fR).symm.trans (congrArg (totalCost Wb (fun _=>1/24)) he)
  have kb:∀f:I→SU2,totalCost Wb (fun _=>1/24) kB≤totalCost Wb (fun _=>1/24) f:=by
    intro f
    let fR:=fun i:I=>f i*P i
    have he:(fun i=>fR i*(P i)⁻¹)=f:=by funext i; simp [fR]
    calc
      totalCost Wb (fun _=>1/24) kB=totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k:=hCost k
      _≤totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) fR:=hk fR
      _=totalCost Wb (fun _=>1/24) f:=by
        exact (hCost fR).symm.trans (congrArg (totalCost Wb (fun _=>1/24)) he)
  let rev:=actualOldNativeRawReverseOrderEquiv432
  have hRev:∀i j o,Wb j i (rev o)=(Wb i j o)⁻¹:=by
    intro i j o
    simp_rw [Wb,actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    rw [actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y]
    group
  have hSelf:∀i o,Wb i i o=1:=by
    intro i o
    simp_rw [Wb,actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    rw [actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y]
    group
  have he:=actualOldNativeBasedRootedUniformUnique432 U (fineCenter step.L step.hL hNM y) T.lift σ T.r0 ε hε
    hsmall hBsmall rev hRev hSelf hW s hs hbox hH hB kB hrB krB hb kb
  funext i
  exact mul_right_cancel (congrFun he i)

/- The original rawSiteOK event itself supplies the based weak bank,
with one δF chosen before the roster and volume. -/
set_option maxHeartbeats 1500000 in
theorem actualOldNativeRawSiteOKUniformUnique432(U:Config N.val)(y:Site M.val)
    (hδF:0≤δF)(ρ:ℝ)(hερ:δF<ρ)(hsmall:3*δF<1)
    (hBρ:actualOldNativeUniformLogBound432 δF<ρ)
    (hBπ:actualOldNativeUniformLogBound432 δF<Real.pi)
    (hcap:∀A:ActualOldBasedMatrixBank432 I,∀z:FrameVec I,
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2)
    (hOK:rawSiteOK432 G U y)
    (h k:I→SU2)(hr:h T.r0=1)(kr:k T.r0=1)
    (hh:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)
    (hk:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q):h=k:=by
  let r:=fineCenter step.L step.hL hNM y
  let σ:=T.order y
  have hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r T.lift σ) i j o)≤δF:=by
    intro i j o
    rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i j o σ]
    exact (hOK i j o σ).le
  let s:Set (FrameVec I):=Metric.closedBall 0 (actualOldNativeUniformLogBound432 δF)
  have hb:0≤actualOldNativeUniformLogBound432 δF:=actualOldNativeUniformLogBoundNonneg432 δF hδF
  have hs:Convex ℝ s:=convex_closedBall _ _
  have hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 δF)→z∈s:=by
    intro z hz
    change dist z 0≤actualOldNativeUniformLogBound432 δF
    rw [dist_zero_right,pi_norm_le_iff_of_nonneg hb]
    exact hz
  have hH:∀z∈s,‖actualFrameJacobian U (actualOrderedFrameTable r T.lift σ) 0 z-frameH0‖≤1/2:=by
    intro z hz
    have hzn:‖z‖≤actualOldNativeUniformLogBound432 δF:=by simpa [s,Metric.mem_closedBall,dist_zero_right] using hz
    have hA:=actualOldBasedPhysicalBankNorm432 U r T.lift σ δF hδF hW
    have hh:=hcap (fun x u o i j=>actualFramePairMatrix U (actualOrderedFrameTable r T.lift σ) 0 x u o i j) z
      (hA.trans_lt hερ) (hzn.trans_lt hBρ)
    rw [actualOldBasedJacobianPhysical432] at hh
    exact hh
  exact actualOldNativeSharedRawRootedUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U y σ δF hδF hW hsmall hBπ s hs hbox hH h k hr kr hh hk
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteOKUniformUnique432
