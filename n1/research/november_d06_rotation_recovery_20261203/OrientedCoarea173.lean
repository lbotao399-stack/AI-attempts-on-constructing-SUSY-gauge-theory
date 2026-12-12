import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite algebra supporting the independently checked analytic coarea arguments. -/
namespace D06OrientedCoarea173

theorem adaptive_rank_tax (n : ℕ) :
    (2*(n : ℚ)+1)^2 * (1/2 : ℚ)^n ≤ 8 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have hq : (2 : ℚ) ≤ n := by exact_mod_cast hn
      have hp : (0 : ℚ) ≤ (1/2 : ℚ)^n := pow_nonneg (by norm_num) _
      have hpoly : (2*(n : ℚ)+3)^2 ≤ 2*(2*(n : ℚ)+1)^2 := by
        nlinarith [sq_nonneg ((n : ℚ)-2)]
      rw [Nat.cast_succ,pow_succ]
      calc
        _ = (2*(n : ℚ)+3)^2 * ((1/2 : ℚ)^n * (1/2)) := by ring
        _ ≤ (2*(2*(n : ℚ)+1)^2) * ((1/2 : ℚ)^n * (1/2)) :=
          mul_le_mul_of_nonneg_right hpoly (mul_nonneg hp (by norm_num))
        _ = (2*(n : ℚ)+1)^2 * (1/2 : ℚ)^n := by ring
        _ ≤ 8 := ih
    · have hn' : n=0 ∨ n=1 := by omega
      rcases hn' with h | h <;> subst n <;> norm_num

theorem original_signed_window (Z0 Zt b price : ℚ)
    (hZ : 0 ≤ Z0) (hd : |Zt - Z0| ≤ Z0*(b*price))
    (hp : b*price ≤ 1/2) :
    Z0/2 ≤ Zt ∧ Zt ≤ 3*Z0/2 := by
  have h := le_trans hd (mul_le_mul_of_nonneg_left hp hZ)
  have h' := abs_le.mp h
  constructor <;> linarith [h'.1,h'.2]

theorem link_window_price (v u : ℚ) (hu : u ≠ 0) :
    (v/u)/(2*(u/4)) = 2*v/u^2 := by
  field_simp [hu]
  ring

theorem scaled_link_flow (v u : ℚ) (hu : u ≠ 0) :
    u*(v/u^2) = v/u := by
  field_simp [hu]

theorem equal_small_mass_tangent (m c ε : ℚ)
    (h : c=1+m-ε) :
    m+1-c=ε ∧ (1-c)/2=(-m+ε)/2 := by
  rw [h]
  constructor <;> ring

theorem skew_colour_cancel (w x y z : ℚ) :
    w*w*0 + w*x*y + x*w*(-y) + x*x*0 + z-z = 0 := by ring

#print axioms adaptive_rank_tax
#print axioms original_signed_window
#print axioms link_window_price
#print axioms scaled_link_flow
#print axioms equal_small_mass_tangent
#print axioms skew_colour_cancel
end D06OrientedCoarea173
