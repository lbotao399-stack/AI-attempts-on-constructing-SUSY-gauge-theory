import SectorFourth.Second

/-! Convergence in measure and simultaneous extraction on one subsequence. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem in_measure {f : ℕ → α → ℂ} {c : ℂ}
    (hi : ∀ n, Integrable (fun x => ‖f n x - c‖^2) μ)
    (h : Tendsto (fun n => ∫ x, ‖f n x - c‖^2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε he
  rw [← ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top,
    ENNReal.toReal_zero]
  have hp := sq_pos_of_pos he
  have hu := h.div_const (ε^2)
  rw [zero_div] at hu
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_) hu
  rw [le_div_iff₀ hp,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hp.le)
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hi n) (ε^2))
  intro a ha
  exact pow_le_pow_left₀ he.le ha 2

theorem MomentLimit.measure {w : ℕ → Block T} {z : ℂ} (h : MomentLimit T w z)
    (hd : Decomposes D) :
    TendstoInMeasure D.μ (fun n a => vev (D.F a).theory (w n)) atTop (fun _ => z) := by
  haveI := D.prob
  exact in_measure (fun n => err_integrable hd (h.1 n) z) (h.l2 hd)

#print axioms SectorFourth.in_measure
#print axioms SectorFourth.MomentLimit.measure

end SectorFourth
end
