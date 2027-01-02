import ExactContacts.FiniteDifference
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Positive quadratic nodes and bounded central weights
-/

noncomputable section
namespace ExactContacts.Sampling

open Finset
variable {m j d : ℕ} {x : ℝ}

def nodes (m : ℕ) := (range (2*m+1)).erase m

def node (m j : ℕ) : ℝ := (((j:ℝ)-m)/m)^2

def coeff (m j : ℕ) : ℝ := (-1:ℝ)^(2*m-j) * (2*m).choose j

def weight (m j : ℕ) : ℝ := -coeff m j / coeff m m

theorem coeff_abs (m j : ℕ) : |coeff m j| = ((2*m).choose j:ℝ) := by
  simp [coeff,abs_mul,abs_pow]

theorem center (m : ℕ) : coeff m m ≠ 0 := by
  apply abs_pos.mp
  rw [coeff_abs]
  exact_mod_cast Nat.choose_pos (by omega : m ≤ 2*m)

theorem small_weight (m j : ℕ) : |weight m j| ≤ 1 := by
  rw [weight,abs_div,abs_neg,div_le_one (abs_pos.mpr (center _)),coeff_abs,coeff_abs]
  exact_mod_cast Nat.choose_le_centralBinom j m

theorem positive_node (p : 0 < m) (a : j ∈ nodes m) :
    (m:ℝ)⁻¹^2 ≤ node m j ∧ node m j ≤ 1 := by
  obtain ⟨e,t⟩ := mem_erase.mp a
  have h := mem_range.mp t
  have u : (0:ℝ) < m := by exact_mod_cast p
  have k : 1 ≤ |(j:ℝ)-m| := by
    rcases lt_or_gt_of_ne e with b|b
    · have y : (j:ℝ)+1 ≤ m := by exact_mod_cast b
      linarith [neg_le_abs ((j:ℝ)-m)]
    have y : (m:ℝ)+1 ≤ j := by exact_mod_cast b
    linarith [le_abs_self ((j:ℝ)-m)]
  have w : |(j:ℝ)-m| ≤ m := by
    have y : (j:ℝ) ≤ 2*m := by exact_mod_cast (Nat.le_of_lt_succ h)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
  rw [node,div_pow,←sq_abs ((j:ℝ)-m)]
  constructor
  · rw [inv_pow,←one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ k) (by positivity)
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) w _

end ExactContacts.Sampling
