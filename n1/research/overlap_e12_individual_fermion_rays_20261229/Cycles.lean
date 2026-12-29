import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Rays
set_option maxHeartbeats 1000000

/-!
Count a directed witness graph at fixed roots. Suppress polynomials
in the running scale and use the nominal turn factor T = n^(1/4).
One cut can cost the maximal side n on a long cycle.
-/

theorem three_slots {m w n T : ℝ}
    (hm : 0 ≤ m) (hw : m ≤ w) (ht : 1 ≤ T) (hn : T ^ 4 ≤ n) :
    m ^ 4 * n * T ^ 3 ≤ m ^ 2 * w ^ 2 * n ^ 2 := by
  have pos : 0 ≤ T := by linarith
  have pn : 0 ≤ n := (by positivity : 0 ≤ T ^ 4).trans hn
  have f : T ^ 3 ≤ n := by
    have h := mul_le_mul_of_nonneg_left ht (pow_nonneg pos 3)
    linarith
  have g : m ^ 4 ≤ m ^ 2 * w ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hw 2) (sq_nonneg m)
    linarith
  calc
    _ = m ^ 4 * (n * T ^ 3) := by ring
    _ ≤ m ^ 4 * (n * n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left f pn) (by positivity)
    _ ≤ m ^ 2 * w ^ 2 * (n * n) := mul_le_mul_of_nonneg_right g (by positivity)
    _ = _ := by ring

variable {ι : Type*}

theorem long_cycle (s : Finset ι) (pay h : ι → ℝ) {m w n T : ℝ}
    (hm : 0 ≤ m) (hw : m ≤ w) (ht : 1 ≤ T) (hn : T ^ 4 ≤ n)
    (positive : ∀ i ∈ s, 0 ≤ pay i)
    (other : ∀ i ∈ s, pay i ≤ h i ^ 2) :
    (m ^ 4 * n * T ^ 3) * ∏ i ∈ s, pay i ≤
      (m ^ 2 * w ^ 2 * n ^ 2) * ∏ i ∈ s, h i ^ 2 := by
  exact mul_le_mul (three_slots hm hw ht hn) (Finset.prod_le_prod positive other)
    (Finset.prod_nonneg positive) (by positivity)

/-- If the arrow points into the variable cut on the nonray,
    the ray endpoint is already in the enlarged nonray cell.
    Then the opposite arrow has only T choices up to polynomials. -/
theorem mixed_reciprocal {h n T : ℝ} (hh : 0 ≤ h) (small : h ≤ n)
    (ht : 0 ≤ T) : h ^ 4 * T ≤ (n ^ 2 * h ^ 2) * T := by
  apply mul_le_mul_of_nonneg_right _ ht
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh small 2) (sq_nonneg h)
  linarith

/-- Count in quarter powers of the spacing. A bad two-cycle takes
    two rays, except possibly once. One variation costs two units. -/
theorem quarter_left (q doubled special : ℕ) (many : 2 ≤ q)
    (uses : 2 * doubled + special ≤ q) (single : special ≤ 1) :
    2 + doubled + special + 1 ≤ 2 * q := by omega

theorem tree_left (q terminals doubled special : ℕ)
    (many : 2 ≤ q) (uses : 2 * doubled + special ≤ q)
    (single : special ≤ 1) (count : q ≤ terminals) :
    2 + doubled + special + 1 + 2 * (terminals - q) ≤ 2 * terminals := by
  have h := quarter_left q doubled special many uses single
  omega

#print axioms Overlap.Rays.three_slots
#print axioms Overlap.Rays.long_cycle
#print axioms Overlap.Rays.mixed_reciprocal
#print axioms Overlap.Rays.quarter_left
#print axioms Overlap.Rays.tree_left

end Overlap.Rays
