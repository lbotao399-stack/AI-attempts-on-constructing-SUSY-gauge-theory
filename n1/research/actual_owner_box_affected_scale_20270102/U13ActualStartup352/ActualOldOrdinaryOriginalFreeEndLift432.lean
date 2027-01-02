import ActualOldOrdinaryActualEndOrderRead432
import ActualOldOrdinaryFineShiftCarry432
import Mathlib.Data.ZMod.Basic
/-! Literal original path lift source, pinned historical
native_referee_source_packet229_20261231/ActualOccupiedSharpOpenPathBank432
blob bbb8cdb505b1e6e6028927a5da1ef4d304e90eed and
ActualOccupiedFreeCellCompressionSymbol432 blob8dfac6f304769d815a75d90cf6ca93baa9341b13.
Fine index actual site val mod L and spin; lift L*d±centered digit.
The genuine common fine-end shift uses +carry particle and −carry
hole, exactly the previously proved physical Fourier difference,
not a guessed sign convention. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryOriginalFineCellIndex432(N L:ℕ)(hL:0<L)
    (x:Fin 4→ZMod N)(spin:Fin 4):ActualOldOrdinaryFineCell432 L:=
  (fun i=>⟨(x i).val%L,Nat.mod_lt _ hL⟩,spin)

def actualOldOrdinaryOriginalFreeLift432(L:ℕ)(r:HistAlias L)(d:LiftVector)(particle:Bool):LiftVector:=
  fun i=>(L:ℤ)*d i+(if particle then 1 else -1)*actualHistAliasOffset432 L r i

theorem actualOldOrdinaryOriginalFreeLiftAtSite432(N L:ℕ)(hL:0<L)
    (x:Fin 4→ZMod N)(spin:Fin 4)(d:LiftVector)(particle:Bool)(i:Fin 4):
    actualOldOrdinaryOriginalFreeLift432 L (actualOldOrdinaryOriginalFineCellIndex432 N L hL x spin).1 d particle i=
      (L:ℤ)*d i+(if particle then 1 else -1)*((((x i).val%L:ℕ):ℤ)-(((L-1)/2:ℕ):ℤ)):=rfl

theorem actualOldOrdinaryOriginalFreeLiftShift432(L:ℕ)(hL:0<L)(r:HistAlias L)
    (d u:LiftVector)(particle:Bool):
    actualOldOrdinaryOriginalFreeLift432 L (actualOldOrdinaryFineShiftResidue432 L hL r u)
      (if particle then d+actualOldOrdinaryFineShiftCarry432 L r u else d-actualOldOrdinaryFineShiftCarry432 L r u)
      particle=
    actualOldOrdinaryOriginalFreeLift432 L r d particle+(if particle then u else -u):=by
  funext i
  have hh:=actualOldOrdinaryFineShiftOffset432 L hL r u i
  cases particle <;>
    simp [actualOldOrdinaryOriginalFreeLift432,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,mul_add,mul_sub] <;>
    omega

theorem actualOldOrdinaryOriginalFreeLiftForward432(L:ℕ)(hL:0<L)(r:HistAlias L)
    (d:LiftVector)(μ:Fin 4)(particle:Bool):
    let dc:=Pi.single μ (actualOldOrdinaryFineForwardCarry432 L r μ)
    actualOldOrdinaryOriginalFreeLift432 L (actualOldOrdinaryFineForwardResidue432 L hL r μ)
      (if particle then d+dc else d-dc) particle=
    actualOldOrdinaryOriginalFreeLift432 L r d particle+
      (if particle then Pi.single μ (1:ℤ) else -(Pi.single μ (1:ℤ))):=by
  funext i
  have hh:=actualOldOrdinaryFineForwardOffset432 L hL r μ i
  by_cases hi:i=μ
  · subst i
    cases particle <;>
      simp [actualOldOrdinaryOriginalFreeLift432,Pi.single_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,mul_add,mul_sub] at hh ⊢ <;>
      omega
  · cases particle <;>
      simp [actualOldOrdinaryOriginalFreeLift432,Pi.single_apply,hi,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at hh ⊢ <;>
      omega

theorem actualOldOrdinaryOriginalFreeLiftCommon432(L:ℕ)(r:HistAlias L)(d:LiftVector)(particle:Bool):
    actualOldOrdinaryOriginalFreeLift432 L r
      (actualOldOrdinaryActualEndDisplacement432 (!particle) d) particle=
    if particle then (fun i=>(L:ℤ)*d i+actualHistAliasOffset432 L r i)
    else -(fun i=>(L:ℤ)*d i+actualHistAliasOffset432 L r i):=by
  funext i
  cases particle <;>
    simp [actualOldOrdinaryOriginalFreeLift432,actualOldOrdinaryActualEndDisplacement432,Pi.neg_apply] <;> ring

theorem actualOldOrdinaryOriginalFreeLiftCommonShift432(L:ℕ)(hL:0<L)(r:HistAlias L)
    (d u:LiftVector)(particle:Bool):
    actualOldOrdinaryOriginalFreeLift432 L (actualOldOrdinaryFineShiftResidue432 L hL r u)
      (actualOldOrdinaryActualEndDisplacement432 (!particle) (d+actualOldOrdinaryFineShiftCarry432 L r u))
      particle=
    actualOldOrdinaryOriginalFreeLift432 L r (actualOldOrdinaryActualEndDisplacement432 (!particle) d) particle+
      (if particle then u else -u):=by
  funext i
  have hh:=actualOldOrdinaryFineShiftOffset432 L hL r u i
  cases particle <;>
    simp [actualOldOrdinaryOriginalFreeLift432,actualOldOrdinaryActualEndDisplacement432,
      Pi.add_apply,Pi.sub_apply,Pi.neg_apply,mul_add] <;> omega
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreeLiftAtSite432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreeLiftShift432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreeLiftForward432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreeLiftCommon432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreeLiftCommonShift432
