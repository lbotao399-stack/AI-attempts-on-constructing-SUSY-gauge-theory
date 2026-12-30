import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace ActualHeatEulerDominated432
open MeasureTheory Filter Topology
variable {B : Type} [NormedRing B] [NormOneClass B] [NormedAlgebra ℝ B]

def corrected (X Y : B) (n : ℕ) : B :=
  1 + (n : ℝ)⁻¹ • (X+(n : ℝ)⁻¹ • Y)

theorem corrected_norm_bound (X Y : B) (n : ℕ) (hn : 0<n) :
    ‖corrected X Y n ^ n‖ ≤ Real.exp (‖X‖+‖Y‖) := by
  have hr : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have hr1 : (n:ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast hn
  have h : ‖corrected X Y n‖ ≤ 1+(n:ℝ)⁻¹*(‖X‖+‖Y‖) := by
    unfold corrected
    calc
      _ ≤ ‖(1:B)‖+‖(n:ℝ)⁻¹ • (X+(n:ℝ)⁻¹ • Y)‖ := norm_add_le _ _
      _ = 1+(n:ℝ)⁻¹*‖X+(n:ℝ)⁻¹ • Y‖ := by rw [norm_one,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
      _ ≤ 1+(n:ℝ)⁻¹*(‖X‖+(n:ℝ)⁻¹*‖Y‖) := by
        gcongr
        exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr])
      _ ≤ _ := by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) hr1
  calc
    _ ≤ ‖corrected X Y n‖^n := norm_pow_le _ _
    _ ≤ (Real.exp ((n:ℝ)⁻¹*(‖X‖+‖Y‖)))^n :=
      pow_le_pow_left₀ (norm_nonneg _) (h.trans (by simpa [add_comm] using Real.add_one_le_exp ((n:ℝ)⁻¹*(‖X‖+‖Y‖)))) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hn.ne'),one_mul]

theorem corrected_norm_uniform (X Y : B) (n : ℕ) (C : ℝ)
    (hC : ‖X‖+‖Y‖≤C) : ‖corrected X Y n ^ n‖≤Real.exp C := by
  by_cases hn : n=0
  · subst n
    rw [pow_zero,norm_one]
    exact Real.one_le_exp ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hC)
  · exact (corrected_norm_bound X Y n (Nat.pos_of_ne_zero hn)).trans (Real.exp_le_exp.mpr hC)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Exact fixed finite gauge convergence of physical approximants.
Bound is fixed-regulator and may depend on N, beta, and heat time. -/
theorem finite_heat_limit_nonneg (F : ℕ→Ω→ℂ) (f : Ω→ℂ)
    (M : ℝ) (hmeas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : ∀ n,∀ᵐ z ∂μ, ‖F n z‖≤M)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n=>F n z) atTop (𝓝 (f z)))
    (hp : ∀ n,0≤(∫ z,F n z ∂μ).re) :
    0≤(∫ z,f z ∂μ).re := by
  have h := tendsto_integral_of_dominated_convergence (fun _ : Ω=>M) hmeas
    (integrable_const _) hb hl
  have hr := (Complex.continuous_re.tendsto _).comp h
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hr hp
#print axioms corrected_norm_bound
#print axioms corrected_norm_uniform
#print axioms finite_heat_limit_nonneg
end ActualHeatEulerDominated432
