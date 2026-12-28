import XuGap.RimPower

/-!
# From vacuum covariance to the growth hypothesis

Only finite sums enter. The same calculation works for a full tensor,
a chiral spinor and its conjugate. The vector being boosted can be a
single component selected before the trial energies are chosen.
-/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type*} [Fintype I]

theorem row_cost (z : I → ℂ) (x : I → H) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hz : ∀ i, ‖z i‖^2 ≤ A) (hx : ∀ i, ‖x i‖^2 ≤ B) :
    ‖∑ i, z i • x i‖^2 ≤ (Fintype.card I : ℝ)^2*A*B := by
  have h (i : I) : ‖z i • x i‖ ≤ √A * √B := by
    rw [norm_smul]
    exact mul_le_mul (Real.le_sqrt_of_sq_le (hz i)) (Real.le_sqrt_of_sq_le (hx i))
      (norm_nonneg _) (Real.sqrt_nonneg _)
  have ht := (norm_sum_le _ _).trans (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,mul_assoc]

variable {Λ : Type*} {V : Λ → Type*} [∀ l, NormedAddCommGroup (V l)]
    [∀ l, InnerProductSpace ℂ (V l)]
    {μ : Λ → Measure (ℝ × Spatial)} {p q : ℕ} {C r : ℝ}

/-- The boost identity is stated on spectral sets after undoing the
unitary. It does not require a globally finite measure for a field. -/
theorem boostGrowth_of_rows (F : ∀ l, I → ℝ → V l)
    (hh : ∀ l i b, 0 < b → b ≤ r → ‖F l i b‖^2 ≤ C*b^p)
    (hc : 0 ≤ C)
    (hv : ∀ l (n : ℕ), 0 < n → ∀ u : Spatial, ‖u‖ = 1 → ∃ z : I → ℂ,
      (∀ i, ‖z i‖^2 ≤ (n:ℝ)^q) ∧ ∀ b, 0 < b → b ≤ r →
        μ l (aimedCap n u b) = ENNReal.ofReal (‖∑ i, z i • F l i b‖^2)) :
    BoostGrowth μ p q ((Fintype.card I:ℝ)^2*C) r := by
  intro l n hn u hu b hb hr
  obtain ⟨z,hz,e⟩ := hv l n hn u hu
  rw [e b hb hr]
  apply ENNReal.ofReal_le_ofReal
  exact (row_cost z (fun i => F l i b) (by positivity : 0 ≤ (n:ℝ)^q)
    (by positivity : 0 ≤ C*b^p) hz (fun i => hh l i b hb hr)).trans_eq (by ring)

#print axioms XuGap.row_cost
#print axioms XuGap.boostGrowth_of_rows
end XuGap
