import SectorRunning.Truncation

/-! A bound for the Euclidean reading from two mixture observations. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable {f : ℕ → α → ℂ} {b : α → ℂ} {z : ℂ}

theorem measure_of_loss (hi : ∀ n, Integrable (fun a => loss z (f n a)) μ)
    (h : Tendsto (fun n => ∫ a, loss z (f n a) ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop (fun _ => z) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε he
  rw [← ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top,
    ENNReal.toReal_zero]
  have hp := lt_min (sq_pos_of_pos he) zero_lt_one
  have hu := h.div_const (min (ε^2) 1)
  rw [zero_div] at hu
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_) hu
  rw [le_div_iff₀ hp,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hp.le)
    (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ => loss_pos z _) (hi n) (min (ε^2) 1))
  intro a ha
  exact min_le_min (pow_le_pow_left₀ he.le ha 2) le_rfl

def budget (u : ℂ) (v : ℝ) (z : ℂ) : ℝ := v + ‖z‖^2 - 2 * (u * conj z).re

theorem budget_zero (z : ℂ) : budget z (‖z‖^2) z = 0 := by
  simp only [budget, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  ring

theorem budget_limit {a : ℕ → ℂ} {b : ℕ → ℝ} {u : ℂ} {v : ℝ}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v)) (z : ℂ) :
    Tendsto (fun n => budget (a n) (b n) z) atTop (𝓝 (budget u v z)) :=
  (hb.add_const _).sub (((Complex.continuous_re.tendsto _).comp
    (ha.mul_const (conj z))).const_mul (2:ℝ))

#print axioms SectorRunning.measure_of_loss
#print axioms SectorRunning.budget
#print axioms SectorRunning.budget_zero
#print axioms SectorRunning.budget_limit

end SectorRunning
end
