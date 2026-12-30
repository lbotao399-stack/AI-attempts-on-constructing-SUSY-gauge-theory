import OriginalActualRepairInstructionDistinct851
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Actual common signed-axis order in four dimensions. A signed
permutation has a diagonal ±1 action after a common permutation
period; squaring that action gives identity. The original h=384
(2^4·4!) works without assuming a separate closed monodromy. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section

def axisSign (e:Fin 4→Bool)(j:Fin 4):ℤ:=if e j then -1 else 1

def iterSign (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool):ℕ→Fin 4→ℤ
 | 0,_=>1
 | k+1,j=>axisSign e j*iterSign p e k (p j)

theorem iterSignSquare (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(k:ℕ)(j:Fin 4):
    iterSign p e k j^2=1:=by
  induction k generalizing j with
  | zero=>rfl
  | succ k ih=>
    rw [iterSign,mul_pow,ih]
    have h:axisSign e j^2=1:=by unfold axisSign;split <;> norm_num
    rw [h,one_mul]

theorem signedAxisRead (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index)(j:Fin 4):
    signedAxis p e v j=axisSign e j*v (p j):=by
  change (if e j then -(v (p j)) else v (p j))=_
  unfold axisSign
  split <;> ring

theorem linOrbitRead (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index)(k:ℕ)(j:Fin 4):
    linOrbit (signedAxis p e) v k j=iterSign p e k j*v ((p^k) j):=by
  induction k generalizing j with
  | zero=>simp [linOrbit,iterSign]
  | succ k ih=>
    rw [linOrbit,signedAxisRead,ih,iterSign,pow_succ,Equiv.Perm.mul_apply]
    ring

theorem linOrbitAdd (A:Index→+Index)(v:Index)(k l:ℕ):
    linOrbit A v (k+l)=linOrbit A (linOrbit A v k) l:=by
  induction l with
  | zero=>rfl
  | succ l ih=>rw [Nat.add_succ,linOrbit,linOrbit,ih]

theorem doublePermutationPeriod (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index)(a:ℕ)
    (hp:p^a=1):
    linOrbit (signedAxis p e) v (a+a)=v:=by
  rw [linOrbitAdd]
  funext j
  rw [linOrbitRead,hp,Equiv.Perm.one_apply,linOrbitRead,hp,Equiv.Perm.one_apply]
  rw [←mul_assoc,←pow_two,iterSignSquare,one_mul]

theorem nativePermutationPeriod (p:Equiv.Perm (Fin 4)):p^24=1:=by
  have h:p ^ Fintype.card (Equiv.Perm (Fin 4))=1:=pow_card_eq_one
  have hc:Fintype.card (Equiv.Perm (Fin 4))=24:=by rw [Fintype.card_perm];decide
  rw [hc] at h
  exact h

theorem actualSignedPeriod (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index):
    linOrbit (signedAxis p e) v 384=v:=by
  have hp:p^192=1:=by
    rw [show (192:ℕ)=24*8 by decide,pow_mul,nativePermutationPeriod,one_pow]
  exact doublePermutationPeriod p e v 192 hp

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairInstructionOrbit851.linOrbitRead
#print axioms XuGap.ActualRepairInstructionOrbit851.doublePermutationPeriod
#print axioms XuGap.ActualRepairInstructionOrbit851.actualSignedPeriod
