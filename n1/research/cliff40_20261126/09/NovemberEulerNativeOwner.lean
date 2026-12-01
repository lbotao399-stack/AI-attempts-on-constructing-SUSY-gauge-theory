import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace NovemberEulerNativeOwner

theorem child_fee (b : ℝ) (hb : 0 ≤ b) (hw : b ≤ 1/8) (n : ℕ) :
    b^(n+2) / (n+2 : ℕ) ≤ (1/4)*(1/2)^n*b := by
  have h8 : b ≤ 1/8 := hw
  have h1 : b ^ (n+1) ≤ (1/4)*(1/2)^n := by
    rw [pow_succ]
    calc
      b^n*b ≤ (1/2)^n*(1/4) :=
        mul_le_mul (pow_le_pow_left₀ hb (by linarith) n)
          (by linarith) hb (by positivity)
      _ = _ := by ring
  have hc : 1 ≤ (↑(n+2) : ℝ) := by exact_mod_cast (show 1 ≤ n+2 by omega)
  calc
    b^(n+2) / (↑(n+2) : ℝ) ≤ b^(n+2) := div_le_self (by positivity) hc
    _ = b^(n+1)*b := by rw [pow_succ]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 hb

def digit : List ℕ → ℕ
  | [] => 1
  | n::s => (n+2)*digit s

theorem digit_pos (s : List ℕ) : 0 < digit s := by
  induction s with
  | nil => simp [digit]
  | cons n s ih => exact Nat.mul_pos (by omega) ih

theorem digit_strict (s : List ℕ) (n : ℕ) : digit s < digit (n::s) := by
  simp only [digit]
  have h := digit_pos s
  nlinarith [Nat.zero_le (n * digit s)]

theorem degree_tail (w kappa a : ℝ) (m : ℕ) (_hw : 0 ≤ w) (hkappa : 1 ≤ kappa)
    (_ha : 0 ≤ a) (h : kappa^m*a ≤ 3*kappa*w) :
    a ≤ 3*kappa*w / kappa^m :=
  (le_div_iff₀ (pow_pos (by linarith) _)).2 (by simpa [mul_comm] using h)

theorem quadratic_tail (w a : ℝ) (hw : 0 < w)
    (h : (1/(8*w))^2*a ≤ 3*(1/(8*w))*w) : a ≤ 24*w^2 := by
  have hz : 8*w ≠ 0 := by positivity
  field_simp at h
  nlinarith

theorem masked_parent {R : Type*} [CommRing R] (H a b : R) (h : H*H=H) :
    (1+H*a)*(1+H*b) = 1+H*(a+b+a*b) := by
  calc
    _ = 1+H*a+H*b+(H*H)*(a*b) := by ring
    _ = _ := by rw [h]; ring

theorem overlap_not_exclusion {R : Type*} [CommRing R] (a b : R) :
    (1+a)*(1+b) - (1+a+b) = a*b := by ring

theorem root_price {ι : Type*} (A : Finset ι) (w q v : ι → ℝ)
    (hq : ∀ i ∈ A, q i ≤ 3*w i)
    (hv : ∀ i ∈ A, 0 ≤ v i) :
    ∑ i ∈ A, v i*q i ≤ 3 * ∑ i ∈ A, v i*w i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  calc
    v i*q i ≤ v i*(3*w i) := mul_le_mul_of_nonneg_left (hq i hi) (hv i hi)
    _ = _ := by ring

#print axioms child_fee
#print axioms digit_pos
#print axioms digit_strict
#print axioms degree_tail
#print axioms quadratic_tail
#print axioms masked_parent
#print axioms overlap_not_exclusion
#print axioms root_price
end NovemberEulerNativeOwner
