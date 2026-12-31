import OriginalActualRepairInstructionLaw851
import OriginalActualRepairCyclicSymmetry851

/-! Direct actual RHS ξ physical signed torus affine action,
not arbitrary cycle permutation. The spatial convention here
is the old pullback signedAxis(p,e); for LEFT tag action g
use (p,e) representing g^{-1}, as the oriented-axis group
and pullback matrices compose in opposite order. Source only. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldXiSignedTorus432 (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool):
    Site n≃+Site n where
  toFun x:=fun j=>if e j then -(x(p j)) else x(p j)
  invFun x:=fun j=>if e(p.symm j) then -(x(p.symm j)) else x(p.symm j)
  left_inv x:=by
    funext j
    by_cases h:e(p.symm j) <;> simp [h]
  right_inv x:=by
    funext j
    by_cases h:e j <;> simp [h]
  map_add' x y:=by
    funext j
    by_cases h:e j <;> simp [h,Pi.add_apply,neg_add]

def actualOldXiAffineTorus432 (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t:Site n):
    Site n≃Site n where
  toFun x:=actualOldXiSignedTorus432 p e x+t
  invFun y:=(actualOldXiSignedTorus432 p e).symm (y-t)
  left_inv x:=by simp
  right_inv y:=by simp

theorem actualOldXiNativeDisplacement432(p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index):
    actualOldXiSignedTorus432 (n:=n) p e (nativeDisplacement v)=
      nativeDisplacement (signedAxis p e v):=by
  funext j
  by_cases h:e j <;> simp [actualOldXiSignedTorus432,nativeDisplacement,signedAxis,h]

theorem actualOldXiAffineShift432(p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t:Site n)
    (v:Index)(x:Site n)(k:ℕ):
    actualOldXiAffineTorus432 p e t (x+k•nativeDisplacement v)=
      actualOldXiAffineTorus432 p e t x+k•nativeDisplacement (signedAxis p e v):=by
  change actualOldXiSignedTorus432 p e (x+k•nativeDisplacement v)+t=
    actualOldXiSignedTorus432 p e x+t+k•nativeDisplacement (signedAxis p e v)
  rw [map_add,map_nsmul,actualOldXiNativeDisplacement432]
  abel

def actualOldXiDisplacementEquiv432(p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(R:ℕ):
    RecordDisplacement R≃RecordDisplacement R where
  toFun:=signedDisplacementRead p e R
  invFun:=signedDisplacementRead p.symm (fun j=>e(p.symm j)) R
  left_inv v:=by
    apply Subtype.ext;apply Subtype.ext
    exact signedInverseLeft p e v.val.val
  right_inv v:=by
    apply Subtype.ext;apply Subtype.ext
    exact signedInverseRight p e v.val.val

theorem actualOldXiCyclePeriodEq432(p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index):
    cyclePeriod (n:=n) (signedAxis p e v)=cyclePeriod (n:=n) v:=by
  unfold cyclePeriod
  rw [←actualOldXiNativeDisplacement432 (n:=n) p e v]
  exact (actualOldXiSignedTorus432 (n:=n) p e).addOrderOf_eq _

end
end XuGap.ActualRepairInstructionOrbit851
