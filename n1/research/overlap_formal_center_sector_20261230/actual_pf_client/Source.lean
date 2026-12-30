import Unique
import Mathlib.Data.Nat.Choose.Basic

/-! The sign converting left odd-source order to field order applies to
the whole wave, independently of the number of zero modes. -/
set_option autoImplicit false
noncomputable section
open Majorana1655 Finset
namespace Actual1655
variable {I : Type} [LinearOrder I] [Fintype I]

theorem switch_once (n : ℕ) (z : ℂ) : signed (n % 2 == 1) z = (-1:ℂ)^n * z := by
  have e : (-1 : ℂ)^n = (-1:ℂ)^(n%2) := by
    nth_rw 1 [← Nat.mod_add_div n 2]
    simp [pow_add,pow_mul]
  rw [e]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h|h <;> simp [signed,h]

omit [Fintype I] in
theorem source_conversion (p : Column I) (rs : List (I → ℂ)) (s : Finset I) :
    cofactor true p rs s = (-1:ℂ)^(rs.length.choose 2) * cofactor false p rs s := by
  induction rs generalizing s with
  | nil => simp [cofactor]
  | cons r rs ih =>
    rw [cofactor,cofactor,List.length_cons,Nat.choose_succ_succ rs.length 1,
      Nat.choose_one_right,pow_add,Bool.true_and,Bool.false_and,switch_once]
    change _ = _ * (∑ j ∈ s, r j * (rankSign j s * cofactor false p rs (s.erase j)))
    rw [mul_assoc]
    apply congrArg ((-1:ℂ)^rs.length * ·)
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ih]
    ring

theorem emit_swap (r t : I → ℂ) (v : Column I) :
    emit r (emit t v) = -emit t (emit r v) := by
  rw [emit_apply,emit_apply r v,map_sum,← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [map_smul,up_emit,smul_neg]

theorem emit_repeat (r : I → ℂ) (v : Column I) : emit r (emit r v) = 0 := by
  have h := emit_swap r r v
  funext s
  exact add_self_eq_zero.mp (add_eq_zero_iff_eq_neg.mpr (congrFun h s))

theorem adjacent (p : Column I) (r t : I → ℂ) (rs : List (I → ℂ)) (s : Finset I) :
    cofactor false p (r::t::rs) s = -cofactor false p (t::r::rs) s := by
  rw [← actRows_at,← actRows_at]
  exact congrFun (emit_swap r t (actRows false p rs)) s

theorem repeated (p : Column I) (r : I → ℂ) (rs : List (I → ℂ)) (s : Finset I) :
    cofactor true p (r::r::rs) s = 0 := by
  rw [source_conversion,← actRows_at]
  change _ * emit r (emit r (actRows false p rs)) s = 0
  rw [emit_repeat,Pi.zero_apply,mul_zero]

#print axioms switch_once
#print axioms source_conversion
#print axioms emit_swap
#print axioms emit_repeat
#print axioms adjacent
#print axioms repeated
end Actual1655
