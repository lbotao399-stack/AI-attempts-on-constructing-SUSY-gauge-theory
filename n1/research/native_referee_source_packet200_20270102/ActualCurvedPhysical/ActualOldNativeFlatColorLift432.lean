import ActualOldNativeBareCutProjectionPaths432
import XuGap.ActualU1AdjointAlgebraU01
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
local notation "Spin" => ActualOldNativeSpinSite432 n
abbrev ActualOldNativeFlatSpinOp432(n:ℕ):=Matrix (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) ℂ

def actualOldNativeFlatColorLift432(A:ActualOldNativeFlatSpinOp432 n):Op n:=
  fun i j=>if i.2.2=j.2.2 then A (i.1,i.2.1) (j.1,j.2.1) else 0

def actualOldNativeFlatColorSlotEquiv432(n:ℕ):(ActualOldNativeSpinSite432 n×Fin 3)≃Slot n where
  toFun i:=(i.1.1,i.1.2,i.2)
  invFun i:=((i.1,i.2.1),i.2.2)
  left_inv _:=rfl
  right_inv _:=rfl

theorem actualOldNativeFlatColorLiftMul432(A B:ActualOldNativeFlatSpinOp432 n):
    actualOldNativeFlatColorLift432 (A*B)=actualOldNativeFlatColorLift432 A*actualOldNativeFlatColorLift432 B:=by
  classical
  ext i j
  unfold actualOldNativeFlatColorLift432
  simp only [Matrix.mul_apply]
  rw [←(actualOldNativeFlatColorSlotEquiv432 n).sum_comp]
  change (if i.2.2=j.2.2 then ∑x:Spin,A (i.1,i.2.1) x*B x (j.1,j.2.1) else 0)=
    ∑x:Spin×Fin 3,(if i.2.2=x.2 then A (i.1,i.2.1) x.1 else 0)*
      (if x.2=j.2.2 then B x.1 (j.1,j.2.1) else 0)
  rw [Fintype.sum_prod_type (f:=fun x:Spin×Fin 3=>(if i.2.2=x.2 then A (i.1,i.2.1) x.1 else 0)*
      (if x.2=j.2.2 then B x.1 (j.1,j.2.1) else 0))]
  by_cases h:i.2.2=j.2.2
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single i.2.2]
    · simp [actualOldNativeFlatColorSlotEquiv432,h]
    · intro c _ hc
      simp [actualOldNativeFlatColorSlotEquiv432,Ne.symm hc]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc:i.2.2=c
    · have hj:c≠j.2.2:=by intro he;exact h (hc.trans he)
      simp [hc,hj]
    · simp [hc]

theorem actualOldNativeFlatColorLiftOne432:
    actualOldNativeFlatColorLift432 (1:ActualOldNativeFlatSpinOp432 n)=(1:Op n):=by
  ext i j
  by_cases h:i.2.2=j.2.2
  · simp [actualOldNativeFlatColorLift432,Matrix.one_apply,h,Prod.ext_iff]
  · simp [actualOldNativeFlatColorLift432,Matrix.one_apply,h,Prod.ext_iff]

theorem actualOldNativeFlatColorLiftAdd432(A B:ActualOldNativeFlatSpinOp432 n):
    actualOldNativeFlatColorLift432 (A+B)=actualOldNativeFlatColorLift432 A+actualOldNativeFlatColorLift432 B:=by
  ext i j
  by_cases h:i.2.2=j.2.2 <;> simp [actualOldNativeFlatColorLift432,h]

theorem actualOldNativeFlatColorLiftScale432(z:ℂ)(A:ActualOldNativeFlatSpinOp432 n):
    actualOldNativeFlatColorLift432 (z • A)=z • actualOldNativeFlatColorLift432 A:=by
  ext i j
  by_cases h:i.2.2=j.2.2 <;> simp [actualOldNativeFlatColorLift432,h]

theorem actualOldNativeFlatColorLiftStar432(A:ActualOldNativeFlatSpinOp432 n):
    actualOldNativeFlatColorLift432 (star A)=star (actualOldNativeFlatColorLift432 A):=by
  ext i j
  change (if i.2.2=j.2.2 then star (A (j.1,j.2.1) (i.1,i.2.1)) else 0)=
    star (if j.2.2=i.2.2 then A (j.1,j.2.1) (i.1,i.2.1) else 0)
  by_cases h:i.2.2=j.2.2
  · rw [if_pos h,if_pos h.symm]
  · rw [if_neg h,if_neg (Ne.symm h),star_zero]
theorem actualOldNativeFlatColorLiftPow432(A:ActualOldNativeFlatSpinOp432 n)(k:ℕ):
    actualOldNativeFlatColorLift432 (A^k)=(actualOldNativeFlatColorLift432 A)^k:=by
  induction k with
  | zero=>simp [actualOldNativeFlatColorLiftOne432]
  | succ k ih=>rw [pow_succ,actualOldNativeFlatColorLiftMul432,ih,pow_succ]

theorem actualOldNativeBareFlatShiftColor432(cut:NativeSite n)(μ:Fin 4):
    actualOldNativeBareCutShift432 cut (fun _=>1) μ=
      actualOldNativeFlatColorLift432 (fun i j:Spin=>if j.1=advance i.1 μ∧i.2=j.2 then
        if toNativeSite i.1 μ=cut μ then -1 else 1 else 0):=by
  ext i j
  have h1:adMatrix (1:SU2)=1:=adjoint_one
  have hc(c d:Fin 3):(adjColor (1:SU2) c d:ℂ)=if c=d then 1 else 0:=by
    have h:=congrFun (congrFun h1 c) d
    simpa [adMatrix,Matrix.one_apply] using h
  unfold actualOldNativeBareCutShift432 actualOldNativeFlatColorLift432
  rw [hc]
  by_cases h:i.2.2=j.2.2 <;> by_cases hs:j.1=advance i.1 μ∧i.2.1=j.2.1 <;> simp [h,hs]
theorem actualOldNativeBareLiftSpinColor432(T:Matrix (Fin 4) (Fin 4) ℂ):
    liftSpin (n:=n) T=actualOldNativeFlatColorLift432 (fun i j:Spin=>if i.1=j.1 then T i.2 j.2 else 0):=by
  ext i j
  by_cases h:i.2.2=j.2.2 <;> by_cases hs:i.1=j.1 <;> simp [liftSpin,actualOldNativeFlatColorLift432,h,hs]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatColorLiftMul432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareFlatShiftColor432
