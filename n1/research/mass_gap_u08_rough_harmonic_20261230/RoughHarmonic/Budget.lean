import RoughHarmonic.Line

/-!
# The cost of the transverse line budgets

Sum the cube variation first and use Cauchy–Schwarz on the full
product. Neither estimate uses the number of transverse lines.
-/
namespace RoughHarmonic
noncomputable section
variable {I X : Type*} [Fintype I] [Fintype X]

theorem product_cs (u v : X → I → ℝ) :
    (∑ x, ∑ i, u x i * v x i) ≤
      Real.sqrt (∑ x, ∑ i, u x i ^ 2) * Real.sqrt (∑ x, ∑ i, v x i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : X × I => u z.1 z.2) (fun z => v z.1 z.2)
  simp only [Fintype.sum_prod_type] at h
  exact (Real.le_sqrt_of_sq_le h).trans_eq (Real.sqrt_mul (by positivity) _)

theorem square_cs (v u : X → I → ℝ) :
    (∑ x, ∑ i, v x i ^ 2 * u x i) ≤
      Real.sqrt (∑ x, ∑ i, v x i ^ 4) * Real.sqrt (∑ x, ∑ i, u x i ^ 2) := by
  have h := product_cs (fun x i => v x i ^ 2) u
  have he : (∑ x, ∑ i, (v x i ^ 2) ^ 2) = ∑ x, ∑ i, v x i ^ 4 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← he]
  exact h

theorem total_variation (σ : Equiv.Perm I) (v : X → I → ℝ) :
    (∑ x, ∑ i, |v x (σ i) ^ 3 - v x i ^ 3|) ≤
      3 * Real.sqrt (∑ x, ∑ i, v x i ^ 4) *
        Real.sqrt (∑ x, ∑ i, (v x (σ i) - v x i) ^ 2) := by
  let diff := fun x i => |v x (σ i) - v x i|
  have hs : (∑ x, ∑ i, v x (σ i) ^ 4) = ∑ x, ∑ i, v x i ^ 4 :=
    Finset.sum_congr rfl fun x _ => Equiv.sum_comp σ (fun i => v x i ^ 4)
  have h₁ := square_cs (fun x i => v x (σ i)) diff
  have h₂ := square_cs v diff
  rw [hs] at h₁
  simp only [diff, sq_abs] at h₁ h₂
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => cube_variation (v x (σ i)) (v x i)))
  simp only [mul_assoc, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [h, h₁, h₂]

variable {n : ℕ}

theorem budget_nonneg (σ : Equiv.Perm (Axis n)) (v : Axis n → ℝ)
    (hv : ∀ i, 0 ≤ v i) : 0 ≤ lineBudget σ v := by
  unfold lineBudget
  exact add_nonneg (div_nonneg
    (Finset.sum_nonneg fun i _ => pow_nonneg (hv i) _) (by positivity))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- One directional bound, in the unnormalised lattice norm. -/
theorem budget_sum (σ : Equiv.Perm (Axis n)) (v : X → Axis n → ℝ) :
    (∑ x, lineBudget σ (v x)) ≤
      Real.sqrt (∑ x, ∑ i, v x i ^ 4) *
        (Real.sqrt (∑ x, ∑ i, v x i ^ 2) / (n+1 : ℝ) +
          3 * Real.sqrt (∑ x, ∑ i, (v x (σ i) - v x i) ^ 2)) := by
  have h := square_cs v v
  simp only [← pow_succ] at h
  have hdiv := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n+1 : ℝ))
  simp only [lineBudget, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
  simp only [div_eq_mul_inv] at hdiv
  exact (add_le_add hdiv (total_variation σ v)).trans_eq (by ring)

end
end RoughHarmonic

#print axioms RoughHarmonic.product_cs
#print axioms RoughHarmonic.square_cs
#print axioms RoughHarmonic.total_variation
#print axioms RoughHarmonic.budget_nonneg
#print axioms RoughHarmonic.budget_sum
