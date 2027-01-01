import OriginalActualCenteredCellLabelCount851
import Mathlib.Tactic

/-! Actual centered parent increment on the physical native torus.
Both quotient and crossing flag use the true centered offset;
the exact seam is included before passing to the coarse ZMod. -/
namespace XuGap.ActualReplicaParent851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem quotientSeam (L m a c:ℕ):
    ((a%(L*m)+c)/L)%m=((a+c)/L)%m:=by
  calc
    _=((a%(L*m)+c)%(L*m))/L:=(Nat.mod_mul_right_div_self _ _ _).symm
    _=((a+c)%(L*m))/L:=by rw [Nat.add_comm (a%(L*m)) c,Nat.add_mod_mod,Nat.add_comm c a]
    _=_:=Nat.mod_mul_right_div_self _ _ _

def crosses (L:ℕ)(x:Site n)(j:Fin 4):Prop:=
  L ∣ (coord x j).val+(L-1)/2+1

instance crossesDecidable (L:ℕ)(x:Site n)(j:Fin 4):Decidable (crosses L x j):=by
  unfold crosses
  infer_instance

theorem coordAdvance (x:Site n)(j i:Fin 4):
    coord (advance x j) i=if j=i then coord x i+1 else coord x i:=by
  fin_cases j <;> fin_cases i <;> simp [coord,advance]

omit [NeZero m] in
theorem parentAdvance (L:ℕ)(hn:n=L*m)(x:Site n)(j i:Fin 4):
    nativeCenteredParent (m:=m) L (advance x j) i =
      nativeCenteredParent (m:=m) L x i+(if j=i ∧ crosses L x j then 1 else 0):=by
  classical
  unfold nativeCenteredParent
  rw [coordAdvance]
  by_cases he:j=i
  · subst i
    simp only [if_true,true_and]
    let a:ℕ:=(coord x j).val
    let c:ℕ:=(L-1)/2
    have hseam : (((a+1)%n+c)/L)%m=((a+c+1)/L)%m:=by
      rw [hn,quotientSeam]
      congr 2
      omega
    have hv:(coord x j+1).val=(a+1)%n:=by simp [Fin.val_add,a]
    rw [hv]
    change (((((a+1)%n+c)/L:ℕ):ZMod m)) =
      (((a+c)/L:ℕ):ZMod m)+(if L∣a+c+1 then 1 else 0)
    rw [←ZMod.natCast_mod _ m,hseam,ZMod.natCast_mod,Nat.succ_div]
    by_cases h:L∣a+c+1 <;> simp [h]
  · simp [he]

theorem crossesOther (L:ℕ)(x:Site n)(j i:Fin 4)(hne:j≠i):
    crosses L (advance x j) i ↔ crosses L x i:=by
  unfold crosses
  rw [coordAdvance,if_neg hne]

end
end XuGap.ActualReplicaParent851
#print axioms XuGap.ActualReplicaParent851.quotientSeam
#print axioms XuGap.ActualReplicaParent851.parentAdvance
#print axioms XuGap.ActualReplicaParent851.crossesOther
