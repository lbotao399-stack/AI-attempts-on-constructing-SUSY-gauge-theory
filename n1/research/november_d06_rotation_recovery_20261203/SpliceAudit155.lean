import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory
namespace D06SpliceAudit155

-- Truncated odds cannot drop by more than exp(-s) where the log-score
-- drops by at most s. This applies even when the oracle has positive log odds.
theorem clipped_exp_near (a b s : ℝ) (hs : 0 ≤ s) (h : b - s ≤ a) :
    Real.exp (-s) * min 1 (Real.exp b) ≤ min 1 (Real.exp a) := by
  apply le_min
  · calc
      _ ≤ Real.exp (-s) * 1 := mul_le_mul_of_nonneg_left (min_le_left ..) (Real.exp_pos _).le
      _ ≤ 1 := by simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  · calc
      _ ≤ Real.exp (-s) * Real.exp b := mul_le_mul_of_nonneg_left (min_le_right ..) (Real.exp_pos _).le
      _ = Real.exp (b - s) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp a := Real.exp_le_exp.mpr h

-- REAL measure/integral, arbitrary measurable favorable root set. Geometric
-- Haar volume, smoothness, the Wilson inputs and the physical measure are not
-- assumed proved here; the review supplies them separately.
theorem integrate_oracle_near_set {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (hS : MeasurableSet S)
    (ell : X → ℝ) (u s : ℝ) (hs : 0 ≤ s)
    (hclose : ∀ x ∈ S, u - s ≤ ell x)
    (hint : Integrable (fun x => min 1 (Real.exp (ell x))) μ) :
    (Real.exp (-s) * min 1 (Real.exp u)) * μ.real S
       ≤ ∫ x, min 1 (Real.exp (ell x)) ∂μ := by
  refine le_trans (setIntegral_ge_of_const_le_real hS (measure_ne_top μ S)
    (fun x hx => clipped_exp_near (ell x) u s hs (hclose x hx)) hint.integrableOn) ?_
  apply setIntegral_le_integral hint
  exact Filter.Eventually.of_forall fun x => le_min (by norm_num) (Real.exp_pos _).le

-- Successive overlap contraction on a finite prefix tree. The kernel in each
-- term depends on the entire realized prefix; no product-law premise.
open scoped BigOperators
private def prefixMass {I : Type*} [Fintype I]
    (w : ℕ → List I → I → ℝ) : ℕ → List I → ℝ
  | 0, _ => 1
  | n+1, x => ∑ i, w n x i * prefixMass w n (i :: x)

private def layerBudget (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => b n * layerBudget b n

theorem conditionalAffinityChain {I : Type*} [Fintype I]
    (p q : ℕ → List I → I → ℝ) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hstep : ∀ n x, ∑ i, Real.sqrt (p n x i) * Real.sqrt (q n x i) ≤ b n)
    (n : ℕ) (x : List I) :
    prefixMass (fun k y i => Real.sqrt (p k y i) * Real.sqrt (q k y i)) n x ≤ layerBudget b n := by
  have hpos (m : ℕ) : 0 ≤ layerBudget b m := by
    induction m with
    | zero => exact zero_le_one
    | succ k ih => exact mul_nonneg (hb k) ih
  induction n generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [prefixMass, layerBudget]
    calc
      _ ≤ ∑ i, (Real.sqrt (p k x i) * Real.sqrt (q k x i)) * layerBudget b k := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (i :: x))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (∑ i, Real.sqrt (p k x i) * Real.sqrt (q k x i)) * layerBudget b k :=
        (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hstep k x) (hpos k)

#print axioms conditionalAffinityChain
#print axioms clipped_exp_near
#print axioms integrate_oracle_near_set
end D06SpliceAudit155
