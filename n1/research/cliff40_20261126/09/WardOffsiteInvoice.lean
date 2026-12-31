import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace WardOffsiteInvoice

/-- Symmetric half-sum preserves the common individual-entry bound. -/
theorem sym_half_entry (x y b : ℝ) (hx : |x| ≤ b) (hy : |y| ≤ b) :
    |(x+y)/2| ≤ b := by
  rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  have h := (abs_add_le x y).trans (add_le_add hx hy)
  linarith

/-- Summing individual coefficient majorants over a fixed finite set. -/
theorem envelope_sum {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ I, a i ≤ b i) :
    ∑ i ∈ I, a i ≤ ∑ i ∈ I, b i :=
  Finset.sum_le_sum hab

/-- A three-factor row invoice after summing at the actual two matches.
The same result on transposes prices columns. -/
theorem two_leg_row {ι κ ν : Type*}
    (I : Finset ι) (J : Finset κ) (L : Finset ν)
    (u : ι → ℝ) (c : ι → κ → ℝ) (v : κ → ν → ℝ)
    (A C D : ℝ)
    (hu : ∀ i ∈ I, 0 ≤ u i) (hc : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ c i j)
    (hA : (∑ i ∈ I, u i) ≤ A)
    (hC : ∀ i ∈ I, (∑ j ∈ J, c i j) ≤ C)
    (hD : ∀ j ∈ J, (∑ k ∈ L, v j k) ≤ D)
    (hCd : 0 ≤ C*D) (hD0 : 0 ≤ D) :
    ∑ i ∈ I, u i * (∑ j ∈ J, c i j * (∑ k ∈ L, v j k)) ≤ A*C*D := by
  calc
    _ ≤ ∑ i ∈ I, u i*(∑ j ∈ J, c i j*D) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hu i hi)
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hD j hj) (hc i hi j hj)
    _ = ∑ i ∈ I, u i*((∑ j ∈ J,c i j)*D) := by
      simp only [Finset.sum_mul]
    _ ≤ ∑ i ∈ I, u i*(C*D) := by
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC i hi) hD0) (hu i hi)
    _ = (∑ i ∈ I,u i)*(C*D) := by rw [Finset.sum_mul]
    _ ≤ A*(C*D) := mul_le_mul_of_nonneg_right hA hCd
    _ = A*C*D := by ring

/-- Distance weights at matched coordinates are legitimate by triangle. -/
theorem metric_product (a b c θ : ℝ) (hθ : 0 ≤ θ) (ht : c ≤ a+b) :
    Real.exp (θ*c) ≤ Real.exp (θ*a)*Real.exp (θ*b) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left ht hθ
  linarith

/-- Endpoint distance to a fixed read set costs at most the matched-leg
distance. No locality claim about the principal inverse's reads. -/
theorem projected_endpoint_weight (di dj a b θ : ℝ)
    (hθ : 0 ≤ θ) (hi : di ≤ a) (hj : dj ≤ b) :
    Real.exp (θ*di)*Real.exp (θ*dj) ≤
      Real.exp (θ*a)*Real.exp (θ*b) := by
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hθ))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hθ))
    (Real.exp_pos _).le (Real.exp_pos _).le

/-- Both unit-radius diagonal and offsite prices have the same positive
product upper bound; physical radius scaling must be paid twice. -/
theorem both_filters (d o g b s r : ℝ)
    (hd : d ≤ g*b) (ho : o ≤ g*b) (hs : s = g*b) :
    r^2*d ≤ r^2*s ∧ r^2*o ≤ r^2*s := by
  rw [hs]
  exact ⟨mul_le_mul_of_nonneg_left hd (sq_nonneg _),
         mul_le_mul_of_nonneg_left ho (sq_nonneg _)⟩

/-- Final diagonal inverse arithmetic remains conditional on the actual
radius-rescaled bound. -/
theorem finite_geometric_sum_le (a : ℝ) (ha : 0 ≤ a) (h : a ≤ 1/2) (p : ℕ) :
    ∑ k ∈ Finset.range p, a^(k+1) ≤ 1-a^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    have hmul := mul_nonneg (pow_nonneg ha p) (show 0 ≤ 1-2*a by linarith)
    rw [pow_succ]
    linarith

theorem single_bound_half (a e q : ℝ) (p : ℕ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (h : (e+1)*a ≤ 1/2)
    (hq : q ≤ (e+∑ k ∈ Finset.range p,a^(k+1))*a) : q ≤ 1/2 := by
  have hhalf : a ≤ 1/2 := by nlinarith
  have hg := finite_geometric_sum_le a ha hhalf p
  have hp : 0 ≤ a^p := pow_nonneg ha _
  have ht : e+∑ k ∈ Finset.range p,a^(k+1) ≤ e+1 := by linarith
  exact hq.trans ((mul_le_mul_of_nonneg_right ht ha).trans h)

#print axioms sym_half_entry
#print axioms envelope_sum
#print axioms two_leg_row
#print axioms metric_product
#print axioms projected_endpoint_weight
#print axioms both_filters
#print axioms finite_geometric_sum_le
#print axioms single_bound_half
end WardOffsiteInvoice
