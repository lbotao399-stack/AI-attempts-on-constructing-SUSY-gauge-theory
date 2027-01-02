import TargetThinAnnihilator.Payment

/-! All charges are against one measure. Each list can have its own exceptional set. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def allowance (m : ℕ) (b : ℝ) (B : ℕ → ℝ) :=
  ∑ k ∈ Finset.range (m/2), coefficient b (k+1) *
    ((m.descFactorial (2*(k+1)) : ℝ) * B (k+1))

omit [Fintype n] in
theorem integrated (v : Ω → List n → ℝ) (s : Finset n) {b : ℝ}
    (hb : 0 ≤ b) {B : ℕ → ℝ}
    (hv : ∀ k, 1 ≤ k → 2*k ≤ s.card → ∀ l, orders s k l →
     Integrable (fun u => v u l) μ ∧ (∫ u, v u l ∂μ) ≤ B k) :
    Integrable (fun u => payment (v u) s b) μ ∧
    (∫ u, payment (v u) s b ∂μ) ≤ allowance s.card b B := by
  have hi (k : ℕ) (hk : k ∈ Finset.range (s.card/2)) :=
    (integrate_tariff (μ := μ) v s [] (k+1)
      (fun l hl => (hv (k+1) (by omega) (by rw [Finset.mem_range] at hk; omega) l hl).1)).1
  have hm (k : ℕ) (hk : k ∈ Finset.range (s.card/2)) :=
    (hi k hk).const_mul (coefficient b (k+1))
  unfold payment
  refine ⟨integrable_finsetSum _ hm, ?_⟩
  rw [integral_finsetSum _ hm]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [integral_const_mul]
  rw [Finset.mem_range] at hk
  exact mul_le_mul_of_nonneg_left
    (integral_tariff_le v s [] (k+1) (μ := μ) (hv (k+1) (by omega) (by omega)))
    (coefficient_nn hb _)

theorem perturbation (f : Ω → Grass n →ₗ[ℂ] ℂ) (M : Ω → Matrix n n ℂ)
    (s : Finset n) {b : ℝ} (hb : 0 ≤ b) (hs : ∀ u, available (M u) s [])
    (hm : ∀ u, f u ≠ 0 → ∀ i j, ‖M u i j‖ ≤ b)
    (hi : Integrable (fun u => f u (gaussianOn (M u)) - f u 1) μ)
    {B : ℕ → ℝ} (hv : ∀ k, 1 ≤ k → 2*k ≤ s.card → ∀ l, orders s k l →
      Integrable (fun u => ‖f u (word l)‖) μ ∧ (∫ u, ‖f u (word l)‖ ∂μ) ≤ B k) :
    ‖∫ u, f u (gaussianOn (M u)) - f u 1 ∂μ‖ ≤ allowance s.card b B := by
  obtain ⟨hint,hle⟩ := integrated (μ := μ) (fun u l => ‖f u (word l)‖) s hb hv
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm hint ?_).trans hle)
  exact fun u => pointwise (f u) (hs u) hb (hm u)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.allowance
#print axioms TargetThinAnnihilator.integrated
#print axioms TargetThinAnnihilator.perturbation
