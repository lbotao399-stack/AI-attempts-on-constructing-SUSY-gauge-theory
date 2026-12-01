import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace NovemberJointOrientedWickPrice

theorem payer_receiver {R : Type*} [Field R] (a r : R) (hr : r ≠ 0) :
    (a/r)*r = a := by field_simp

theorem row_gate (a r m : ℝ) (_hr : 0 < r) (ha : a = r^2) :
    r + a/r + m = 2*r + m := by
  rw [ha]; field_simp; ring

theorem degree_power_bound {A H : ℝ} (hA : 0 ≤ A) (hAH : A < H) (p : ℕ) :
    A^p ≤ H^p :=
  pow_le_pow_left₀ hA hAH.le p

theorem mark_inverse_reserve (A d : ℝ) (ha : 0 ≤ A) (hd : 0 ≤ d) :
    ∀ p : ℕ, (p+1:ℝ)*d*A^p ≤ (A+d)^(p+1) := by
  intro p
  induction p with
  | zero => simp; linarith
  | succ p ih =>
    have hpow := pow_le_pow_left₀ ha (by linarith : A ≤ A+d) (p+1)
    have h1 := mul_le_mul_of_nonneg_left ih ha
    have h2 := mul_le_mul_of_nonneg_left hpow hd
    have hh := add_le_add h1 h2
    calc
      ((p+1:ℕ)+1:ℝ)*d*A^(p+1) =
          A*((p:ℝ)+1)*d*A^p + d*A^(p+1) := by push_cast; rw [pow_succ]; ring
      _ ≤ A*(A+d)^(p+1)+d*(A+d)^(p+1) := by nlinarith only [hh]
      _ = (A+d)^(p+1+1) := by rw [pow_succ]; ring

theorem union_card_double {ι : Type*} [DecidableEq ι] (a b : Finset ι) :
    a.card + b.card ≤ 2*(a∪b).card := by
  have ha := Finset.card_le_card (Finset.subset_union_left (s₁:=a) (s₂:=b))
  have hb := Finset.card_le_card (Finset.subset_union_right (s₁:=a) (s₂:=b))
  omega

theorem face_extraction {s : ℝ} (hs : 1 ≤ s) (n M : ℕ) (hn : n ≤ M) :
    s^n ≤ s^M := by exact pow_le_pow_right₀ hs hn

theorem grade6_rewrite (a : ℝ) (p : ℕ) :
    a^(p+6) = a^6 * a^p := by rw [pow_add, mul_comm]

#print axioms payer_receiver
#print axioms row_gate
#print axioms degree_power_bound
#print axioms mark_inverse_reserve
#print axioms union_card_double
#print axioms face_extraction
#print axioms grade6_rewrite

end NovemberJointOrientedWickPrice
