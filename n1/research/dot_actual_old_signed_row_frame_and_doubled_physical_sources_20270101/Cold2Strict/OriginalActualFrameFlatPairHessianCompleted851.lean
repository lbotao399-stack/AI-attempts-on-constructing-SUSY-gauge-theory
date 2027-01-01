import ActualOldFrameCompletedProjectorCore432

/-! Exact direct pair-incidence Hessian of the actual complete
normalized flat frame objective: p0 times original Hessian is
2P; add only the artificial mean complement I−P, hence H0=I+P.
Source only. -/
namespace XuGap.ActualFrameFlatPairHessianCompleted851
open ActualFrameHessianPrice851 ActualFrameCompletedProjector851
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def siteDelta (i x:I):ℝ:=if i=x then 1 else 0

theorem siteDeltaSum (i:I):∑x,siteDelta i x=1:=by simp [siteDelta]

theorem siteDeltaProductSum (i j:I):∑x,siteDelta i x*siteDelta j x=siteDelta i j:=by
  classical
  rw [Finset.sum_eq_single i]
  · simp [siteDelta,eq_comm]
  · intro x _ hx
    have hi:i≠x:=Ne.symm hx
    simp [siteDelta,hi]
  · simp

theorem actualPairIncidenceCross (i j:I):
    (∑x:I,∑u:I,(siteDelta i x-siteDelta i u)*(siteDelta j x-siteDelta j u))=
      2*(Fintype.card I:ℝ)*siteDelta i j-2:=by
  have h1:(∑x:I,∑u:I,siteDelta i x*siteDelta j x)=
      (Fintype.card I:ℝ)*siteDelta i j:=by
    simp only [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,siteDeltaProductSum,Fintype.card]
  have h2:(∑x:I,∑u:I,siteDelta i u*siteDelta j u)=
      (Fintype.card I:ℝ)*siteDelta i j:=by
    rw [Finset.sum_comm]
    exact h1
  have h3:(∑x:I,∑u:I,siteDelta i x*siteDelta j u)=1:=by
    simp_rw [←Finset.mul_sum,siteDeltaSum,mul_one]
    exact siteDeltaSum i
  have h4:(∑x:I,∑u:I,siteDelta i u*siteDelta j x)=1:=by
    rw [Finset.sum_comm]
    exact h3
  calc
    _=∑x:I,∑u:I,(siteDelta i x*siteDelta j x+siteDelta i u*siteDelta j u-
      siteDelta i x*siteDelta j u-siteDelta i u*siteDelta j x):=by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _=_:=by
      simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
      rw [h1,h2,h3,h4]
      ring

/-- p0-scaled Hessian of p0^-2 times the actual half pair square,
computed by the true two-endpoint incidence. -/
def actualPairHessianScaled : Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun p q=>if p.2=q.2 then
    (Fintype.card I:ℝ)⁻¹*
      ∑x:I,∑u:I,(siteDelta p.1 x-siteDelta p.1 u)*(siteDelta q.1 x-siteDelta q.1 u)
    else 0

theorem actualPairHessianScaled_eq:(actualPairHessianScaled (I:=I))=(2:ℝ) • frameP:=by
  have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  ext p q
  by_cases h:p.2=q.2
  · simp only [actualPairHessianScaled,if_pos h,actualPairIncidenceCross]
    simp [frameP,meanZeroProjector,h,
      siteDelta,Matrix.smul_apply,smul_eq_mul]
    field_simp [hp]
    by_cases hq:p.1=q.1 <;> simp [hq] <;> ring
  · simp [actualPairHessianScaled,frameP,meanZeroProjector,h]

theorem actualPairHessianCompleted_eq:
    (actualPairHessianScaled (I:=I))+(1-frameP)=frameH0:=by
  rw [actualPairHessianScaled_eq,frameH0]
  rw [two_smul]
  abel

end
end XuGap.ActualFrameFlatPairHessianCompleted851
#print axioms XuGap.ActualFrameFlatPairHessianCompleted851.actualPairIncidenceCross
#print axioms XuGap.ActualFrameFlatPairHessianCompleted851.actualPairHessianScaled_eq
#print axioms XuGap.ActualFrameFlatPairHessianCompleted851.actualPairHessianCompleted_eq
