import SectorFourth.Shared

/-! Bounded loss for limits of sector readings. No interchange of an unbounded limit and an average. -/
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

def loss (z u : ℂ) : ℝ := min (‖u - z‖^2) 1

theorem loss_pos (z u : ℂ) : 0 ≤ loss z u :=
  le_min (sq_nonneg _) zero_le_one

theorem loss_bound (z u : ℂ) : ‖loss z u‖ ≤ (1:ℝ) := by
  rw [Real.norm_of_nonneg (loss_pos _ _)]
  exact min_le_right _ _

theorem loss_cont (z : ℂ) : Continuous (loss z) := by
  unfold loss
  fun_prop

theorem loss_limit (hf : ∀ n, Integrable (f n) μ)
    (h : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (b a))) (z : ℂ) :
    Integrable (fun a => loss z (b a)) μ ∧
    Tendsto (fun n => ∫ a, loss z (f n a) ∂μ) atTop (𝓝 (∫ a, loss z (b a) ∂μ)) := by
  have ha (n : ℕ) : AEStronglyMeasurable (fun a => loss z (f n a)) μ :=
    (loss_cont z).comp_aestronglyMeasurable (hf n).aestronglyMeasurable
  have ht : ∀ᵐ a ∂μ, Tendsto (fun n => loss z (f n a)) atTop (𝓝 (loss z (b a))) :=
    h.mono fun _ hu => ((loss_cont z).tendsto _).comp hu
  refine ⟨(integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun _ => loss_bound _ _), ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae _ ha ht
  · exact tendsto_integral_of_dominated_convergence (fun _ => 1) ha
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => loss_bound _ _) ht

#print axioms SectorRunning.loss
#print axioms SectorRunning.loss_pos
#print axioms SectorRunning.loss_bound
#print axioms SectorRunning.loss_cont
#print axioms SectorRunning.loss_limit

end SectorRunning
end
