import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section
namespace ActualNegativeSelectorRadius432

theorem exterior_threshold (t r d : ℝ) (ht : 0 < t) (hr : 0 < r)
    (hd : r * Real.log (2 / t) < d) :
    (2 : ℝ) ≤ t * Real.exp (d / r) := by
  have hpos : 0 < (2 : ℝ) / t := div_pos (by norm_num) ht
  have hl : Real.log (2 / t) < d / r :=
    (lt_div_iff₀ hr).2 (by simpa [mul_comm] using hd)
  have he : 2 / t ≤ Real.exp (d / r) := calc
    2 / t = Real.exp (Real.log (2 / t)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (d / r) := Real.exp_le_exp.mpr hl.le
  calc
    (2 : ℝ) = t * (2 / t) := by field_simp [ht.ne']
    _ ≤ t * Real.exp (d / r) := mul_le_mul_of_nonneg_left he ht.le

theorem selector_radius_iff {X : Type*}
    (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (d : X → X → ℝ) (p : X) (c : X → ℝ)
    (hc : ∀ q, c q ≤ 2) :
    (∀ q, c q ≤ t * Real.exp (d p q / r)) ↔
      (∀ q, d p q ≤ r * Real.log (2 / t) →
        c q ≤ t * Real.exp (d p q / r)) := by
  constructor
  · intro h q _
    exact h q
  · intro h q
    by_cases hq : d p q ≤ r * Real.log (2 / t)
    · exact h q hq
    · exact (hc q).trans (exterior_threshold t r (d p q) ht hr (not_le.mp hq))

def query {X : Type*} [Fintype X] [DecidableEq X]
    (t r : ℝ) (d : X → X → ℝ) (p : X) : Finset X := by
  classical
  exact Finset.univ.filter fun q => d p q ≤ r * Real.log (2 / t)

theorem query_mem {X : Type*} [Fintype X] [DecidableEq X]
    (t r : ℝ) (d : X → X → ℝ) (p q : X) :
    q ∈ query t r d p ↔ d p q ≤ r * Real.log (2 / t) := by
  classical
  simp [query]

theorem selector_finset_iff {X : Type*} [Fintype X] [DecidableEq X]
    (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (d : X → X → ℝ) (p : X) (c : X → ℝ) (hc : ∀ q, c q ≤ 2) :
    (∀ q, c q ≤ t * Real.exp (d p q / r)) ↔
      (∀ q ∈ query t r d p, c q ≤ t * Real.exp (d p q / r)) := by
  rw [selector_radius_iff t r ht hr d p c hc]
  simp only [query_mem]

theorem selector_local {X : Type*} [Fintype X] [DecidableEq X]
    (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (d : X → X → ℝ) (p : X) (c c' : X → ℝ)
    (hc : ∀ q, c q ≤ 2) (hc' : ∀ q, c' q ≤ 2)
    (ha : ∀ q ∈ query t r d p, c q = c' q) :
    (∀ q, c q ≤ t * Real.exp (d p q / r)) ↔
      (∀ q, c' q ≤ t * Real.exp (d p q / r)) := by
  rw [selector_finset_iff t r ht hr d p c hc,
      selector_finset_iff t r ht hr d p c' hc']
  constructor
  · intro h q hq
    rw [← ha q hq]
    exact h q hq
  · intro h q hq
    rw [ha q hq]
    exact h q hq

end ActualNegativeSelectorRadius432

#print axioms ActualNegativeSelectorRadius432.exterior_threshold
#print axioms ActualNegativeSelectorRadius432.selector_radius_iff
#print axioms ActualNegativeSelectorRadius432.selector_finset_iff
#print axioms ActualNegativeSelectorRadius432.selector_local

