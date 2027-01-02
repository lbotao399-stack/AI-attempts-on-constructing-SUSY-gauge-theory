import ActualFirstVariableBox432
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp

/-! Literal original centered ordered draw roster for the soft part of
the first compound. Exact affine hard-two and soft straight mean on
the lifted integer chart. The native physical noalias/path reentry and
the actual rooted minimizing-frame gradient are separate; no periodic
global affine field or completed stationary Hessian assumed here. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section

def actualFirstDrawReverse432(L m:ℕ):
    ActualFirstVariableOffsetChoice L m ≃ ActualFirstVariableOffsetChoice L m where
  toFun d:=fun j i=>(d j i).rev
  invFun d:=fun j i=>(d j i).rev
  left_inv d:=by funext j i; simp
  right_inv d:=by funext j i; simp

theorem actualFirstDrawReverseOffset432(L m:ℕ)(hodd:L%2=1)
    (d:ActualFirstVariableOffsetChoice L m)(i:Fin 4):
    actualFirstVariableOffset L m (actualFirstDrawReverse432 L m d) i=
      -actualFirstVariableOffset L m d i:=by
  unfold actualFirstVariableOffset
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h:(L-1:ℕ)=2*((L-1)/2):=by omega
  change (((d j i).rev.val:ℤ)-(((L-1)/2:ℕ):ℤ))=-(((d j i).val:ℤ)-(((L-1)/2:ℕ):ℤ))
  rw [Fin.val_rev]
  have hlt:=(d j i).isLt
  omega

theorem actualFirstDrawOffsetSumZero432(L m:ℕ)(hodd:L%2=1)(i:Fin 4):
    (∑d:ActualFirstVariableOffsetChoice L m,actualFirstVariableOffset L m d i)=0:=by
  have h:=Equiv.sum_comp (actualFirstDrawReverse432 L m)
    (fun d:ActualFirstVariableOffsetChoice L m=>actualFirstVariableOffset L m d i)
  simp_rw [actualFirstDrawReverseOffset432 L m hodd] at h
  rw [Finset.sum_neg_distrib] at h
  omega

abbrev FirstLiftedCoord432:=Fin 4→ℤ
def firstLiftedAxis432(i:Fin 4):FirstLiftedCoord432:=Pi.single i 1

def firstLiftedAffine432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)
    (z:FirstLiftedCoord432)(i:Fin 4):ℝ :=
  (c/2)*∑j:Fin 4,(z j:ℝ)*b j i

/-- Actual hard two reads at relative fine integer coordinate 2y,
odd physical root 2y+1 removed before writing the lift. -/
theorem actualFirstHardTwoAffineLift432(b:Fin 4→Fin 4→ℝ)(hdiag:∀i,b i i=0)
    (L:ℕ)(hL:0<L)(y:FirstLiftedCoord432)(i:Fin 4):
    firstLiftedAffine432 b (1/(2*(L:ℝ))^2) (fun j=>2*y j) i+
      firstLiftedAffine432 b (1/(2*(L:ℝ))^2)
        (fun j=>2*y j+firstLiftedAxis432 i j) i=
      firstLiftedAffine432 b (1/(L:ℝ)^2) y i:=by
  have hLr:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  have hAxis:(∑j:Fin 4,(firstLiftedAxis432 i j:ℝ)*b j i)=0:=by
    rw [Finset.sum_eq_single i]
    · simp [firstLiftedAxis432,hdiag]
    · intro j _ hj;simp [firstLiftedAxis432,Pi.single_eq_of_ne hj]
    · simp
  unfold firstLiftedAffine432
  push_cast
  simp only [add_mul,mul_assoc,←Finset.mul_sum,Finset.sum_add_distrib,hAxis,add_zero]
  field_simp [hLr] <;> ring

theorem actualFirstSoftAffineStraightLift432(b:Fin 4→Fin 4→ℝ)(hdiag:∀i,b i i=0)
    (L:ℕ)(hL:0<L)(y d:FirstLiftedCoord432)(i:Fin 4):
    (∑k:Fin L,firstLiftedAffine432 b (1/(L:ℝ)^2)
      (fun j=>(L:ℤ)*y j+d j+(k.val:ℤ)*firstLiftedAxis432 i j) i)=
        (1/(2*(L:ℝ)))*∑j:Fin 4,((L:ℝ)*(y j:ℝ)+(d j:ℝ))*b j i:=by
  have hLr:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  have hAxis:(∑j:Fin 4,(firstLiftedAxis432 i j:ℝ)*b j i)=0:=by
    rw [Finset.sum_eq_single i]
    · simp [firstLiftedAxis432,hdiag]
    · intro j _ hj;simp [firstLiftedAxis432,Pi.single_eq_of_ne hj]
    · simp
  have he(k:Fin L):firstLiftedAffine432 b (1/(L:ℝ)^2)
      (fun j=>(L:ℤ)*y j+d j+(k.val:ℤ)*firstLiftedAxis432 i j) i=
      (1/(2*(L:ℝ)^2))*∑j:Fin 4,((L:ℝ)*(y j:ℝ)+(d j:ℝ))*b j i:=by
    unfold firstLiftedAffine432
    push_cast
    simp only [add_mul,mul_assoc,←Finset.mul_sum,Finset.sum_add_distrib,hAxis,mul_zero,add_zero]
    ring
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hLr] <;> ring

theorem actualFirstSoftAffineDrawMean432(b:Fin 4→Fin 4→ℝ)(hdiag:∀i,b i i=0)
    (L m:ℕ)(hL:0<L)(hodd:L%2=1)(y:FirstLiftedCoord432)(i:Fin 4):
    (∑d:ActualFirstVariableOffsetChoice L m,∑k:Fin L,
      firstLiftedAffine432 b (1/(L:ℝ)^2)
        (fun j=>(L:ℤ)*y j+actualFirstVariableOffset L m d j+(k.val:ℤ)*firstLiftedAxis432 i j) i)/
      (Fintype.card (ActualFirstVariableOffsetChoice L m):ℝ)=firstLiftedAffine432 b 1 y i:=by
  letI : Nonempty (ActualFirstVariableOffsetChoice L m):=⟨fun _ _=>⟨0,hL⟩⟩
  have hcard:(Fintype.card (ActualFirstVariableOffsetChoice L m):ℝ)≠0:=by exact_mod_cast (Fintype.card_pos (α:=ActualFirstVariableOffsetChoice L m)).ne'
  have hLc:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  simp_rw [actualFirstSoftAffineStraightLift432 b hdiag L hL y]
  have hzero(j:Fin 4):(∑d:ActualFirstVariableOffsetChoice L m,
      (actualFirstVariableOffset L m d j:ℝ))=0:=by
    exact_mod_cast actualFirstDrawOffsetSumZero432 L m hodd j
  rw [←Finset.mul_sum,Finset.sum_comm]
  have hinner(j:Fin 4):
      (∑d:ActualFirstVariableOffsetChoice L m,
        ((L:ℝ)*(y j:ℝ)+(actualFirstVariableOffset L m d j:ℝ))*b j i)=
      (Fintype.card (ActualFirstVariableOffsetChoice L m):ℝ)*(((L:ℝ)*(y j:ℝ))*b j i):=by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have ho:(∑d:ActualFirstVariableOffsetChoice L m,
        (actualFirstVariableOffset L m d j:ℝ)*b j i)=0:=by
      rw [←Finset.sum_mul,hzero j,zero_mul]
    rw [ho,add_zero]
    simp [Finset.sum_const,nsmul_eq_mul]
  simp_rw [hinner]
  have he:(∑j:Fin 4,(Fintype.card (ActualFirstVariableOffsetChoice L m):ℝ)*
      (((L:ℝ)*(y j:ℝ))*b j i))=
      (Fintype.card (ActualFirstVariableOffsetChoice L m):ℝ)*(L:ℝ)*∑j:Fin 4,(y j:ℝ)*b j i:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  unfold firstLiftedAffine432
  field_simp [hcard,hLc] <;> ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstDrawOffsetSumZero432
#print axioms Step17Source.Occupied.Marked.actualFirstHardTwoAffineLift432
#print axioms Step17Source.Occupied.Marked.actualFirstSoftAffineDrawMean432
