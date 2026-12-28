import MagneticLevel
import OrbitSteps
import XuGap.NativeFourier947

/-!
# Exact characters before and after reduction modulo the orbit length
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open AddChar
variable [NeZero r]

theorem turn_character (j : ZMod n) :
    turnPhase j = ZMod.stdAddChar (-j) := by
  have a := ZMod.stdAddChar_coe (N:=n) (-j.valMinAbs)
  rw [Int.cast_neg,ZMod.coe_valMinAbs] at a
  rw [a,turnPhase,angle]
  push_cast
  congr 1
  ring

theorem char_value (j : ZMod n) :
    ZMod.stdAddChar j =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(j.val:ℂ)/(n:ℂ)) := by
  have a := ZMod.stdAddChar_coe (N:=n) (j.val:ℤ)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_natCast] at a
  exact a

theorem char_natural (n a : ℕ) [NeZero n] :
    ZMod.stdAddChar (a:ZMod n) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(a:ℂ)/(n:ℂ)) := by
  simpa using ZMod.stdAddChar_coe (N:=n) (a:ℤ)

theorem char_lift (k : ZMod n) (r : ℕ) [NeZero r] :
    ZMod.stdAddChar (lifted r k) = ZMod.stdAddChar k := by
  rw [lifted,←Nat.cast_mul,char_natural,char_value]
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  push_cast
  congr 1
  field_simp
  ring

def rowPhase (r : ℕ) [NeZero r] (x : ZMod n) : ℂ :=
  ZMod.stdAddChar (x.val:ZMod (n*r))

theorem rowPhase_norm (x : ZMod n) : ‖rowPhase r x‖ = 1 := stdChar_norm _

theorem straight_turn (h : n=m*r) (x k : ZMod n) :
    turnPhase ((straight h).level (x,k)) =
      star (rowPhase r x)*ZMod.stdAddChar k := by
  change turnPhase ((x.val:ZMod (n*r)) - lifted r k) = _
  rw [turn_character,neg_sub,sub_eq_neg_add,map_add_eq_mul,
    rowPhase,stdChar_star,char_lift]

theorem reversed_turn (h : n=m*r) (x k : ZMod n) :
    turnPhase ((reversed h).level (x,k)) =
      rowPhase r x*ZMod.stdAddChar k := by
  change turnPhase (-(x.val:ZMod (n*r)) - lifted r k) = _
  rw [turn_character,neg_sub,sub_neg_eq_add,add_comm,map_add_eq_mul,rowPhase,char_lift]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.turn_character
#print axioms XuGap.MagneticGrid.char_value
#print axioms XuGap.MagneticGrid.char_natural
#print axioms XuGap.MagneticGrid.char_lift
#print axioms XuGap.MagneticGrid.rowPhase_norm
#print axioms XuGap.MagneticGrid.straight_turn
#print axioms XuGap.MagneticGrid.reversed_turn
