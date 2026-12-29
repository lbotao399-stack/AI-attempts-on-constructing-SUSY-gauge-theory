import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Sum all odd subsets as one linear reading before extracting the scalar.
The massless value vanishes and the derivative is a single compulsory label. -/

namespace ExteriorRead

theorem derivative_cap {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → κ → ℝ) (y : κ → ℝ) {β a C : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, ∑ i, x i j ≤ y j) (hy : a*(∑ j, y j) ≤ C*β) :
    a*(∑ i, ∑ j, x i j) ≤ C*β := by
  rw [Finset.sum_comm]
  apply le_trans _ hy
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) ha

/-- The second and higher orders have been collected in the real
residual at ρ. The scalar is common with the physical vacuum. -/
theorem odd_price {Z Y g r ρ β C o : ℝ} (hz : 1/2 ≤ Z) (ho : 0 ≤ o)
    (hρ : 0 ≤ ρ) (hb : 1 ≤ β) (hy : Y = Z*o)
    (ht : Y = ρ*g + r) (hg : g ≤ C*β) (hr : r ≤ ρ) :
    o ≤ (2*(C+1))*(β*ρ) := by
  have h₁ := mul_le_mul_of_nonneg_right hz ho
  have h₂ := mul_le_mul_of_nonneg_left hg hρ
  have h₃ := mul_le_mul_of_nonneg_left hb hρ
  linarith

/-- At radius sqrt(ρ), the absolute coefficient tail after
removing one power of ρ pays the premise of odd_price. -/
theorem tail_term {ρ : ℝ} (ho : 0 ≤ ρ) (hr : ρ ≤ 1) {j : ℕ} (hj : 2 ≤ j) :
    ρ^j ≤ ρ*(Real.sqrt ρ)^j := by
  have hs := Real.sqrt_nonneg ρ
  have hm : Real.sqrt ρ ≤ 1 := by simpa using Real.sqrt_le_sqrt hr
  calc
    _ = (Real.sqrt ρ)^(j+j) := by rw [pow_add, ← mul_pow, Real.mul_self_sqrt ho]
    _ ≤ (Real.sqrt ρ)^(2+j) := pow_le_pow_of_le_one hs hm (Nat.add_le_add_right hj _)
    _ = _ := by rw [pow_add, Real.sq_sqrt ho]

theorem tail_finite {ρ : ℝ} (ho : 0 ≤ ρ) (hr : ρ ≤ 1)
    (J : Finset ℕ) (c : ℕ → ℝ) (hj : ∀ j ∈ J, 2 ≤ j)
    (ht : (∑ j ∈ J, |c j| * (Real.sqrt ρ)^j) ≤ 1) :
    (∑ j ∈ J, c j * ρ^j) ≤ ρ := by
  apply le_trans _ (mul_le_of_le_one_right ho ht)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j h => ?_
  apply (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ho j)).trans
  apply (mul_le_mul_of_nonneg_left (tail_term ho hr (hj j h)) (abs_nonneg _)).trans
  exact le_of_eq (by ring)

theorem tail_series {ρ r b : ℝ} (ho : 0 ≤ ρ) (hr : ρ ≤ 1) (c : ℕ → ℝ)
    (hc : HasSum (fun j => c j * ρ^(j+2)) r)
    (hs : HasSum (fun j => |c j| * (Real.sqrt ρ)^(j+2)) b) (hb : b ≤ 1) :
    r ≤ ρ := by
  refine (hasSum_le (fun j => ?_) hc (hs.mul_left ρ)).trans (mul_le_of_le_one_right ho hb)
  apply (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ho (j+2))).trans
  apply (mul_le_mul_of_nonneg_left (tail_term ho hr (by omega : 2 ≤ j+2)) (abs_nonneg _)).trans
  exact le_of_eq (by ring)

end ExteriorRead

#print axioms ExteriorRead.derivative_cap
#print axioms ExteriorRead.odd_price
#print axioms ExteriorRead.tail_term
#print axioms ExteriorRead.tail_finite
#print axioms ExteriorRead.tail_series
