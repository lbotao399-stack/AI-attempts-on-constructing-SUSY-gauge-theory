import OriginalActualFrameHessianPrice851
import ActualProtectedRecordGeometryCore432
import Mathlib.Tactic

/-! Actual uniformly centered original frame tangent, full-coordinate
identity completion. Exact H0=I+P inverse I−P/2, absolute row/column
sum1 on the actual patch, no arbitrary inverse/dimension factor.
Source only. -/
namespace XuGap.ActualFrameCompletedProjector851
open ActualFrameHessianPrice851 Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]


def frameMeanMatrix : Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun u v=>if u.2=v.2 then (Fintype.card I:ℝ)⁻¹ else 0

def frameP : Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun u v=>meanZeroProjector u v

theorem frameMeanIdem:(frameMeanMatrix (I:=I))*(frameMeanMatrix (I:=I))=frameMeanMatrix:=by
  classical
  have hcard:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  ext u v
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases h:u.2=v.2
  · simp_rw [frameMeanMatrix]
    rw [if_pos h]
    have hsum:∀x:I,(∑k:Fin 3,
        (if u.2=k then (Fintype.card I:ℝ)⁻¹ else 0)*
        (if k=v.2 then (Fintype.card I:ℝ)⁻¹ else 0))=
        ((Fintype.card I:ℝ)⁻¹)^2:=by
      intro x
      trans ∑k:Fin 3,if k=u.2 then ((Fintype.card I:ℝ)⁻¹)^2 else 0
      · apply Finset.sum_congr rfl
        intro k _
        by_cases hk:k=u.2 <;> simp [hk,eq_comm,h,pow_two]
      · simp
    rw [show (∑x:I,∑k:Fin 3,
        (if u.2=k then (Fintype.card I:ℝ)⁻¹ else 0)*
        (if k=v.2 then (Fintype.card I:ℝ)⁻¹ else 0))=
        ∑x:I,((Fintype.card I:ℝ)⁻¹)^2 by
          apply Finset.sum_congr rfl
          intro x _
          exact hsum x]
    simp only [Finset.sum_const,nsmul_eq_mul]
    field_simp [hcard] <;> simp
  · simp only [frameMeanMatrix,if_neg h]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk:u.2=k
    · have hkv:k≠v.2:=fun he=>h (hk.trans he)
      simp [hk,hkv]
    · simp [hk]

theorem frameP_eq:(frameP (I:=I))=1-frameMeanMatrix:=by
  ext u v
  rcases u with ⟨u,a⟩
  rcases v with ⟨v,b⟩
  by_cases ha:a=b <;> by_cases h:u=v <;>
    simp [frameP,meanZeroProjector,frameMeanMatrix,Matrix.one_apply,ha,h,Prod.ext_iff]

theorem frameP_idem:(frameP (I:=I))*frameP=frameP:=by
  rw [frameP_eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,frameMeanIdem]
  rw [Matrix.one_mul]
  abel

theorem frameComplementMulP:((1:Matrix (FrameSlot I) (FrameSlot I) ℝ)-frameP)*frameP=0:=by
  rw [Matrix.sub_mul,Matrix.one_mul,frameP_idem,sub_self]

theorem frameComplementIdem:
    ((1:Matrix (FrameSlot I) (FrameSlot I) ℝ)-frameP)*(1-frameP)=1-frameP:=by
  rw [Matrix.mul_sub,Matrix.mul_one,frameComplementMulP,sub_zero]

def frameH0 : Matrix (FrameSlot I) (FrameSlot I) ℝ:=1+frameP

def frameH0Inverse : Matrix (FrameSlot I) (FrameSlot I) ℝ:=1-(1/2:ℝ) • frameP

theorem frameH0RightInverse:(frameH0 (I:=I))*frameH0Inverse=1:=by
  unfold frameH0 frameH0Inverse
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,frameP_idem]
  rw [←two_smul ℝ frameP,smul_smul]
  norm_num <;> abel

theorem frameH0LeftInverse:(frameH0Inverse (I:=I))*frameH0=1:=by
  unfold frameH0 frameH0Inverse
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,frameP_idem]
  rw [←two_smul ℝ frameP,smul_smul]
  norm_num <;> abel

theorem frameH0InverseMeanForm:(frameH0Inverse (I:=I))=(1/2:ℝ) • (1+frameMeanMatrix):=by
  rw [frameH0Inverse,frameP_eq]
  ext u v
  simp [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply]
  ring

theorem frameMeanRow (u:FrameSlot I):∑v:FrameSlot I,frameMeanMatrix u v=1:=by
  classical
  have hcard:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp_rw [frameMeanMatrix,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,nsmul_eq_mul]
  field_simp [hcard] <;> simp

theorem frameMeanSymm (u v:FrameSlot I):frameMeanMatrix u v=frameMeanMatrix v u:=by
  simp [frameMeanMatrix,eq_comm]

theorem frameH0InverseEntryNonneg (u v:FrameSlot I):0≤frameH0Inverse u v:=by
  rw [frameH0InverseMeanForm,Matrix.smul_apply,Matrix.add_apply]
  have hp:0≤frameMeanMatrix u v:=by unfold frameMeanMatrix; split <;> positivity
  have hI:0≤(1:Matrix (FrameSlot I) (FrameSlot I) ℝ) u v:=by
    rw [Matrix.one_apply]; split <;> norm_num
  positivity

theorem frameH0InverseAbsRow (u:FrameSlot I):∑v:FrameSlot I,|frameH0Inverse u v|=1:=by
  calc
    _=∑v:FrameSlot I,frameH0Inverse u v:=by
      apply Finset.sum_congr rfl
      intro v _
      exact abs_of_nonneg (frameH0InverseEntryNonneg u v)
    _=_:=by
      rw [frameH0InverseMeanForm]
      simp_rw [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,←Finset.mul_sum,
        Finset.sum_add_distrib,frameMeanRow,Matrix.one_apply,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      norm_num

theorem frameH0InverseSymm (u v:FrameSlot I):frameH0Inverse u v=frameH0Inverse v u:=by
  rw [frameH0InverseMeanForm]
  simp [Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,eq_comm,frameMeanSymm]

theorem frameH0InverseAbsCol (v:FrameSlot I):∑u:FrameSlot I,|frameH0Inverse u v|=1:=by
  calc
    _=∑u:FrameSlot I,|frameH0Inverse v u|:=by
      apply Finset.sum_congr rfl
      intro u _
      rw [frameH0InverseSymm u v]
    _=1:=frameH0InverseAbsRow v

end
end XuGap.ActualFrameCompletedProjector851
#print axioms XuGap.ActualFrameCompletedProjector851.frameP_idem
#print axioms XuGap.ActualFrameCompletedProjector851.frameH0RightInverse
#print axioms XuGap.ActualFrameCompletedProjector851.frameH0LeftInverse
#print axioms XuGap.ActualFrameCompletedProjector851.frameH0InverseAbsRow
#print axioms XuGap.ActualFrameCompletedProjector851.frameH0InverseAbsCol
