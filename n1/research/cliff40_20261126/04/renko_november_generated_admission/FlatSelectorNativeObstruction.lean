import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace FlatSelectorNativeObstruction

theorem read_difference (a b m : ℝ) (h1 : 0 ≤ a) (h2 : 0 ≤ b)
    (h3 : a ≤ m) (h4 : b ≤ m) : |a-b| ≤ m := by
  apply abs_le.mpr
  constructor <;> linarith

theorem first_moment {ι : Type*} [Fintype ι]
    (k r s w : ι → ℝ) (n : ℝ) (hn : 0 ≤ n)
    (hread : ∀ i, |r i-s i| ≤ w i)
    (hsep : (∑ i, k i*(r i-s i)) = n/4) :
    n/4 ≤ ∑ i, w i * |k i| := by
  classical
  calc
    n/4 = |∑ i, k i*(r i-s i)| := by
      rw [hsep, abs_of_nonneg (by positivity : 0 ≤ n/4)]
    _ ≤ ∑ i, |k i*(r i-s i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * |k i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hread i) (abs_nonneg _)

theorem native_cover_charge (v c k d : ℝ) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (_hk : 0 ≤ k) (hd : 0 ≤ d) (h1 : k ≤ v*c) (h2 : d ≤ v*c) :
    k*d ≤ v^2*c^2 := by
  calc
    k*d ≤ (v*c)*(v*c) := mul_le_mul h1 h2 hd (mul_nonneg hv hc)
    _ = v^2*c^2 := by ring

theorem required_price (n τ C H M : ℝ) (hτ : 0 < τ) (hC : 0 < C)
    (hM : n/4 ≤ M) (hupper : M ≤ 4*C*H/τ) :
    n*τ/(16*C) ≤ H := by
  apply (div_le_iff₀ (by positivity : 0 < 16*C)).mpr
  have hh := (le_div_iff₀ hτ).mp hupper
  have hm := mul_le_mul_of_nonneg_right hM hτ.le
  linarith

#print axioms read_difference
#print axioms first_moment
#print axioms native_cover_charge
#print axioms required_price
end FlatSelectorNativeObstruction
