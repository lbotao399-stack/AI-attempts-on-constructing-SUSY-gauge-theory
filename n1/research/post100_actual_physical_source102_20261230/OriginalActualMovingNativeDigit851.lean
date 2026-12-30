import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Literal native periodic torus first centered digit. The displacement
of all later probability boxes is a translation, so each fixed later
digit list preserves the actual endpoint bijection. Four spin seam
signs are transport, not scalar path weights. -/
namespace XuGap.ActualMovingNativeDigit851
open scoped BigOperators
noncomputable section
variable (m L:ℕ)[NeZero m][NeZero L][NeZero (m*L)]
abbrev NativeSite (n:ℕ):=Fin 4→ZMod n
abbrev Digit (L:ℕ):=Fin 4→Fin L

def oneDigit : (ZMod m×Fin L)≃ZMod (m*L):=
  ((Equiv.prodCongr (ZMod.finEquiv m).symm.toEquiv (Equiv.refl (Fin L))).trans finProdFinEquiv).trans
    (ZMod.finEquiv (m*L)).toEquiv

def translatedDigit (s:ZMod (m*L)):(ZMod m×Fin L)≃ZMod (m*L):=
  (oneDigit m L).trans {
    toFun:=fun u=>u+s
    invFun:=fun u=>u-s
    left_inv:=fun u=>add_sub_cancel_right u s
    right_inv:=fun u=>sub_add_cancel u s
  }

def digitZip : (NativeSite m×Digit L)≃(Fin 4→ZMod m×Fin L) where
  toFun p:=fun ν=>(p.1 ν,p.2 ν)
  invFun f:=(fun ν=>(f ν).1,fun ν=>(f ν).2)
  left_inv:=by intro p; cases p; rfl
  right_inv:=by intro f; funext ν; exact Prod.ext rfl rfl

def actualCenteredEndpoint (s:NativeSite (m*L)):
    (NativeSite m×Digit L)≃NativeSite (m*L):=
  (digitZip m L).trans (Equiv.piCongrRight (fun ν:Fin 4=>translatedDigit m L (s ν)))

theorem actualEndpointFormula (s:NativeSite (m*L))(i:NativeSite m)(d:Digit L)(ν:Fin 4):
    actualCenteredEndpoint m L s (i,d) ν=oneDigit m L (i ν,d ν)+s ν:=rfl

theorem actualNativeDigitCard : Fintype.card (Digit L)=L^4:=by
  simp [Digit,Fintype.card_fun]

theorem actualOneDigitVal (i:ZMod m)(d:Fin L):
    (oneDigit m L (i,d)).val=d.val+L*i.val:=by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    cases L with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ L =>
      rfl
end
end XuGap.ActualMovingNativeDigit851
#print axioms XuGap.ActualMovingNativeDigit851.actualEndpointFormula
#print axioms XuGap.ActualMovingNativeDigit851.actualNativeDigitCard
#print axioms XuGap.ActualMovingNativeDigit851.actualOneDigitVal
