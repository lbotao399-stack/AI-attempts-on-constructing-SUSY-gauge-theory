import ExactContacts.SampleRule
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Explicit error amplification at the nonzero nodes
-/

noncomputable section
namespace ExactContacts.Sampling

open Finset
variable {m j d : ℕ} {x : ℝ}
variable {f g : ℝ → ℝ} {k : ℕ} {ε : ℝ}

theorem node_count (m : ℕ) : (nodes m).card = 2*m := by
  rw [nodes,card_erase_of_mem (mem_range.mpr (by omega : m < 2*m+1)),card_range]
  omega

theorem node_loss (p : 0 < m) (a : j ∈ nodes m) (k : ℕ) :
    (node m j ^ k)⁻¹ ≤ (m:ℝ)^(2*k) := by
  have h : (0:ℝ) < m := by exact_mod_cast p
  have t := (positive_node p a).1
  have e := inv_anti₀ (pow_pos (show 0 < (m:ℝ)⁻¹^2 by positivity) k)
    (pow_le_pow_left₀ (by positivity) t k)
  rwa [←pow_mul,inv_pow,inv_inv] at e

theorem sample_error (p : 0 < m)
    (a : ∀ z : ℝ, (m:ℝ)⁻¹^2 ≤ z → z ≤ 1 → |f z - g z| ≤ ε) :
    |sample m k f - sample m k g| ≤ (2*m:ℝ)*(m:ℝ)^(2*k)*ε := by
  have h : (0:ℝ) < m := by exact_mod_cast p
  rw [sample,sample,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ nodes m, ε * (m:ℝ)^(2*k) := by
      refine sum_le_sum fun j t => ?_
      obtain ⟨u,v⟩ := positive_node p t
      have u0 : 0 ≤ node m j := (sq_nonneg _).trans u
      rw [←mul_sub,←sub_div,abs_mul,abs_div,abs_of_nonneg
        (pow_nonneg (le_trans (by positivity) u) _),div_eq_mul_inv]
      apply (mul_le_of_le_one_left (by positivity) (small_weight _ _)).trans
      have b := a _ u v
      exact mul_le_mul b (node_loss p t k) (by positivity) ((abs_nonneg _).trans b)
    _ = _ := by
      rw [sum_const,node_count,nsmul_eq_mul]
      push_cast
      ring

end ExactContacts.Sampling
