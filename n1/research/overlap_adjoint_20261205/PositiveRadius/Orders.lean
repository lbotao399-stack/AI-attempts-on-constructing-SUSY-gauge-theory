import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Finite kernels and exponent bookkeeping in the massive ordinary-list proof. -/
noncomputable section
open Finset
namespace Overlap.PositiveRadius

variable {ι κ τ : Type*}

/-- Eliminate a vertex on a directed cycle. Probability factors are
distributed by square roots on the two incident kernels. -/
theorem collapse (s : Finset ι) (t : Finset κ) (u : Finset τ)
    (f : ι → κ → ℝ) (g : κ → τ → ℝ) :
    ∑ i ∈ s, ∑ k ∈ u, (∑ j ∈ t, f i j * g j k) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ t, f i j ^ 2) * ∑ j ∈ t, ∑ k ∈ u, g j k ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, ∑ k ∈ u, (∑ j ∈ t, f i j ^ 2) * ∑ j ∈ t, g j k ^ 2 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro k _
      exact sum_mul_sq_le_sq_mul_sq t (f i) (fun j => g j k)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum, sum_comm (s := u) (t := t)]

/-- Close the last two edges without deleting the edge at either width. -/
theorem close_cycle (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) (g : κ → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, f i j * g j i) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ t, f i j ^ 2) * ∑ j ∈ t, ∑ i ∈ s, g j i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (s ×ˢ t)
    (fun z => f z.1 z.2) (fun z => g z.2 z.1)
  simp only [sum_product] at h
  rw [sum_comm (s := t) (t := s) (f := fun j i => g j i ^ 2)]
  exact h

/-- The conditional event bound controls the squared kernel norm. -/
theorem edge (s : Finset ι) (t : Finset κ) (p : ι → ℝ) (q : κ → ℝ)
    (f : ι → κ → ℝ) (c : ℝ) (hq : ∀ j ∈ t, 0 ≤ q j)
    (hqt : ∑ j ∈ t, q j = 1) (h : ∀ j ∈ t, ∑ i ∈ s, p i * (f i j)^2 ≤ c) :
    ∑ i ∈ s, ∑ j ∈ t, q j * (p i * (f i j)^2) ≤ c := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ t, q j * c := by
      apply sum_le_sum
      intro j hj
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h j hj) (hq j hj)
    _ = c := by rw [← sum_mul, hqt, one_mul]

/-- Sum a forced recurrence without a depth-dependent prefactor. -/
theorem forcing (B F : ℕ → ℝ) (n : ℕ) (h0 : B 0 = 0) (hn : 0 ≤ B n)
    (h : ∀ j < n, B (j+1) ≤ B j / 2 + F j) :
    ∑ j ∈ range n, B (j+1) ≤ 2 * ∑ j ∈ range n, F j := by
  have he : ∑ j ∈ range n, B (j+1) = (∑ j ∈ range n, B j) + B n := by
    have e := sum_range_succ' B n
    rw [sum_range_succ, h0, add_zero] at e
    exact e.symm
  have hs := sum_le_sum (s := range n)
    (fun j hj => h j (mem_range.mp hj))
  rw [sum_add_distrib] at hs
  simp only [div_eq_mul_inv, ← sum_mul] at hs
  rw [← div_eq_mul_inv] at hs
  linarith

/-- Nonlinear pure mass increment with h at the coarse level and g at the child. -/
theorem mass_step (C L p h g G : ℝ) (hL : 3 ≤ L) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hsmall : 2*C ≤ L) (hg : 0 ≤ g) (hscale : h = L*g)
    (hG : 0 ≤ G) (hh : G ≤ g) (hG' : G ≤ 16*p*g^2) :
    C*L*G + 2*p*(g+G)^2 ≤ 16*p*h^2 := by
  have h1 : C*L*G ≤ 8*p*h^2 := by
    rw [hscale]
    calc
      _ ≤ C*L*(16*p*g^2) :=
        mul_le_mul_of_nonneg_left hG' (by positivity)
      _ ≤ 8*p*(L*g)^2 := by
        nlinarith [mul_le_mul_of_nonneg_right hsmall
          (show 0 ≤ 8 * p * L * g^2 by positivity)]
  have h2 : 2*p*(g+G)^2 ≤ 8*p*h^2 := by
    have h3 : g+G ≤ 2*h := by rw [hscale]; nlinarith
    have h4 : (g+G)^2 ≤ (2*h)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hp]
  linarith

theorem mixed_geometry (i j k : ℝ) (hi : 0 ≤ i) (hk : 0 ≤ k) :
    (2*k+j+i)/250 ≤
      max (15/16*k + 2/5*i - 3/128*j) (9/10*k + 9/100*j - 101/100*i) := by
  by_cases h : i ≥ j/14
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem large_width (w : ℝ) (hw : w ≤ 1) :
    (9:ℝ)/100 < 1/2 - (2-49/100)*w + (w-1/64)*9/8 := by linarith

theorem small_width (w : ℝ) (hw : w ≤ 1/8) :
    (1:ℝ)/4 ≤ 1/2 - 2*w ∧ (1:ℝ)/4 ≤ 1/2 - (2-49/100)*w := by
  constructor <;> linarith

theorem margins :
    (8:ℚ)*(49/100) < 4 ∧ (1:ℚ)/100 + 1/10^6 < 1/64 ∧
    (1:ℚ)/2000 + 10/10^6 < 1/250 ∧ (1:ℚ)/10^9 < 9/10^7 ∧
    (9:ℚ)/10 < 3*(1-1/64)-2*(101/100) ∧
    (1:ℚ)/16 < (3-2/10^9)/32 - 2/10^9 := by norm_num

#print axioms collapse
#print axioms close_cycle
#print axioms edge
#print axioms forcing
#print axioms mass_step
#print axioms mixed_geometry
#print axioms large_width
#print axioms small_width
#print axioms margins
end Overlap.PositiveRadius
