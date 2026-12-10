import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06R112

theorem short_abs_budget {ι : Type*} (short : Finset ι) (c : ι → ℝ)
    (m : ℝ) (hc : ∀ i ∈ short, |c i| ≤ m) :
    (∑ i ∈ short, |c i|) ≤ (short.card : ℝ) * m := by
  calc
    (∑ i ∈ short, |c i|) ≤ ∑ _i ∈ short, m := Finset.sum_le_sum hc
    _ = (short.card : ℝ) * m := by simp

theorem odd_clock_envelope {ι : Type*} (short long : Finset ι)
    (c : ι → ℝ) (m : ℝ) (hc : ∀ i ∈ short, |c i| ≤ m)
    (hl : ∀ i ∈ long, c i ≤ 0)
    (hs : 0 ≤ (∑ i ∈ short, c i) + ∑ i ∈ long, c i) :
    (∑ i ∈ short, |c i|) + (∑ i ∈ long, |c i|) ≤
          2 * (short.card : ℝ) * m := by
  have hb := short_abs_budget short c m hc
  have hshort : (∑ i ∈ short, c i) ≤ ∑ i ∈ short, |c i| :=
    Finset.sum_le_sum fun i _ => le_abs_self (c i)
  have hlong : (∑ i ∈ long, |c i|) = -(∑ i ∈ long, c i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => abs_of_nonpos (hl i hi))
  linarith

theorem real_fourier_envelope {ι : Type*} (short long : Finset ι)
    (c w : ι → ℝ) (m : ℝ) (hc : ∀ i ∈ short, |c i| ≤ m)
    (hl : ∀ i ∈ long, c i ≤ 0)
    (hs : 0 ≤ (∑ i ∈ short, c i) + ∑ i ∈ long, c i)
    (hw : ∀ i, |w i| ≤ 1) :
    (∑ i ∈ short, c i * w i) + (∑ i ∈ long, c i * w i) ≤
        2 * (short.card : ℝ) * m := by
  have hpt (i : ι) : c i * w i ≤ |c i| := by
    calc
      c i * w i ≤ |c i * w i| := le_abs_self _
      _ = |c i| * |w i| := abs_mul _ _
      _ ≤ |c i| * 1 := mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
      _ = |c i| := mul_one _
  have h1 : (∑ i ∈ short, c i * w i) ≤ ∑ i ∈ short, |c i| :=
    Finset.sum_le_sum fun i _ => hpt i
  have h2 : (∑ i ∈ long, c i * w i) ≤ ∑ i ∈ long, |c i| :=
    Finset.sum_le_sum fun i _ => hpt i
  exact le_trans (add_le_add h1 h2) (odd_clock_envelope short long c m hc hl hs)

theorem soft_subset_budget {ι : Type*} (s : Finset ι) (F : ι → ℝ)
    (M C : ℝ) (h : ∀ i ∈ s, F i ≤ C * M) :
    (∑ i ∈ s, F i) ≤ (s.card : ℝ) * (C * M) := by
  calc
    (∑ i ∈ s, F i) ≤ ∑ _i ∈ s, C * M := Finset.sum_le_sum h
    _ = (s.card : ℝ) * (C * M) := by simp

theorem two_axis_average {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ι → κ → ℝ) (A B C : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (h1 : ∀ i j, F i j ≤ C * (A * ∑ i', F i' j))
    (h2 : ∀ i j, F i j ≤ C * (B * ∑ j', F i j')) :
    ∀ i j, F i j ≤ C^2 * (A * (B * ∑ i', ∑ j', F i' j')) := by
  intro i j
  have hs : (∑ i', F i' j) ≤ ∑ i', C * (B * ∑ j', F i' j') :=
    Finset.sum_le_sum (fun i' _ => h2 i' j)
  calc
    F i j ≤ C * (A * ∑ i', F i' j) := h1 i j
    _ ≤ C * (A * ∑ i', C * (B * ∑ j', F i' j')) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hA) hC
    _ = C^2 * (A * (B * ∑ i', ∑ j', F i' j')) := by
      simp only [← Finset.mul_sum]
      ring

#print axioms short_abs_budget
#print axioms odd_clock_envelope
#print axioms real_fourier_envelope
#print axioms soft_subset_budget
#print axioms two_axis_average
end D06R112
