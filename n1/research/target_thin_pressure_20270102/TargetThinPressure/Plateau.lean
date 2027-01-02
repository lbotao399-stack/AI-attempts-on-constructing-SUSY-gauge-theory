import TargetThinPressure.SameGrid

/-! The depth increment and the lattice side are different quantities. Compare them at every prefix with its own earlier ratios, including growing ratios. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
open TargetThinPolynomials TargetThinVolume TargetReconstruction Filter Topology
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m : ℕ} {c : SU2 → ℝ} {β' : ℕ → ℕ → ℝ}
  {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
theorem depth_le {L : ℕ → ℝ} (h : ∀ i, 2 ≤ L i) (j : ℕ) :
    (j:ℝ)+1 ≤ ∏ i ∈ Finset.range j, L i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ]
    exact (show (j:ℝ)+1+1 ≤ ((j:ℝ)+1)*2 by linarith [Nat.cast_nonneg (α := ℝ) j]).trans
      (mul_le_mul ih (h j) (by norm_num) (le_trans (by positivity) ih))

theorem grid_growth {L : ℕ → ℝ} {x₀ c z₀ : ℝ} (hL : ∀ i, 2 ≤ L i)
    (hz : 1 ≤ z₀) (j : ℕ) :
    x₀ + c * ∑ i ∈ Finset.range j, Real.log (L i) ≤
      (|x₀| + |c|) * (z₀ * ∏ i ∈ Finset.range j, L i) := by
  have h := depth_le hL j
  have ht : 1 ≤ ∏ i ∈ Finset.range j, L i := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [← Real.log_prod (fun i _ => by linarith [hL i] : ∀ i ∈ Finset.range j, L i ≠ 0)]
  have hv := Real.log_nonneg ht
  have hg := Real.log_le_self (lt_of_lt_of_le zero_lt_one ht).le
  have hk := le_mul_of_one_le_left (zero_le_one.trans ht) hz
  rw [add_mul]
  exact add_le_add ((le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (ht.trans hk)))
    (mul_le_mul (le_abs_self _) (hg.trans hk) hv (abs_nonneg _))

theorem affine_growth {x₀ c z₀ L : ℝ} (hL : 2 ≤ L) (hz : 1 ≤ z₀) (j : ℕ) :
    x₀ + (j:ℝ) * (c * Real.log L) ≤ (|x₀| + |c|) * (z₀ * L^j) := by
  have e := grid_growth (x₀ := x₀) (c := c) (L := fun _ => L) (fun _ => hL) hz j
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.prod_const] at e
  rwa [mul_left_comm]

end
end TargetThinPressure

#print axioms TargetThinPressure.depth_le
#print axioms TargetThinPressure.grid_growth
#print axioms TargetThinPressure.affine_growth
