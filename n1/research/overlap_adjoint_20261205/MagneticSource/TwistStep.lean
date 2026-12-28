import TwistCopy

/-!
# The sign at a sheet crossing and the two half-periods
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]

def sheetSign (y : ZMod (2*n)) : ℂ := if secondCell y then -1 else 1

theorem base_mod (y : ZMod (2*n)) :
    (baseCell y).val = if y.val < n then y.val else y.val - n := by
  have h := y.val_lt
  rw [baseCell,ZMod.val_natCast]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

omit [NeZero n] in
theorem sheet_split (y : ZMod (2*n)) :
    sheetSign y = if n ≤ y.val then -1 else 1 := by
  simp only [sheetSign,secondCell,decide_eq_true_eq]

omit [NeZero n] in
theorem sheet_norm (y : ZMod (2*n)) : ‖sheetSign y‖ = 1 := by
  rw [sheet_split]
  split <;> simp

theorem plus_rep (y : ZMod (2*n)) (k : ℕ) (h : k ≤ n) :
    (y+k).val = if y.val+k < 2*n then y.val+k else y.val+k-2*n := by
  have b := y.val_lt
  rw [show y+(k:ZMod (2*n)) = ((y.val+k:ℕ) : ZMod (2*n)) by
    rw [Nat.cast_add,ZMod.natCast_zmod_val],ZMod.val_natCast]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem base_succ (y : ZMod (2*n)) : baseCell (y+1) = baseCell y + 1 := by
  have a := plus_rep y 1 (NeZero.one_le)
  rw [Nat.cast_one] at a
  rw [baseCell,a,baseCell]
  split
  · rw [Nat.cast_add,Nat.cast_one]
  · rw [Nat.cast_sub (by omega),Nat.cast_mul,ZMod.natCast_self,mul_zero,sub_zero,
      Nat.cast_add,Nat.cast_one]

theorem sheet_succ (y : ZMod (2*n)) : sheetSign (y+1) =
    sheetSign y * if (baseCell y).val+1=n then -1 else 1 := by
  have a := plus_rep y 1 NeZero.one_le
  rw [Nat.cast_one] at a
  have b := y.val_lt
  rw [sheet_split,a,sheet_split,base_mod]
  split_ifs <;> first | omega | simp

theorem half_base (y : ZMod (2*n)) : baseCell (y+(n:ZMod (2*n))) = baseCell y := by
  apply ZMod.val_injective
  have b := y.val_lt
  rw [base_mod,plus_rep y n le_rfl,base_mod]
  split_ifs <;> omega

theorem half_sign (y : ZMod (2*n)) : sheetSign (y+(n:ZMod (2*n))) = -sheetSign y := by
  have b := y.val_lt
  rw [sheet_split,plus_rep y n le_rfl,sheet_split]
  split_ifs <;> first | omega | simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.base_mod
#print axioms XuGap.MagneticGrid.sheet_split
#print axioms XuGap.MagneticGrid.sheet_norm
#print axioms XuGap.MagneticGrid.plus_rep
#print axioms XuGap.MagneticGrid.base_succ
#print axioms XuGap.MagneticGrid.sheet_succ
#print axioms XuGap.MagneticGrid.half_base
#print axioms XuGap.MagneticGrid.half_sign
