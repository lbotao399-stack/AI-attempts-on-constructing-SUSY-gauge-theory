import ExactContacts.Transfer
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# Averaging holomorphic families before choosing the common radial parameter
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {F : ℂ → α → ℂ} {z : ℂ} {C : ℝ}

theorem slope_measurable (h : ∀ w, ‖w‖ < 2 → AEStronglyMeasurable (F w) μ)
    (p : ‖z‖ < 2) (d : ∀ᵐ x ∂μ, DifferentiableAt ℂ (fun w => F w x) z) :
    AEStronglyMeasurable (fun x => deriv (fun w => F w x) z) μ := by
  let G := fun w x => if ‖w‖ < 2 then slope (fun u => F u x) z w else 0
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f:=G) ?_ ?_
  · intro w
    by_cases k : ‖w‖ < 2
    · simp only [G,if_pos k,slope_def_field,div_eq_mul_inv]
      exact ((h w k).sub (h z p)).mul aestronglyMeasurable_const
    simp only [G,if_neg k]
    exact aestronglyMeasurable_const
  filter_upwards [d] with x dx
  refine (hasDerivAt_iff_tendsto_slope.mp dx.hasDerivAt).congr' ?_
  filter_upwards [(continuousAt_id.norm.eventually (gt_mem_nhds p)).filter_mono
    nhdsWithin_le_nhds] with w hw
  exact (if_pos hw).symm

theorem cauchy_local (p : ‖z‖ < 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ ball z ε, ∀ y ∈ closedBall w ε, ‖y‖ < 2 := by
  refine ⟨(2-‖z‖)/2,by linarith,?_⟩
  intro w a y b
  rw [mem_ball] at a
  rw [mem_closedBall] at b
  have q := dist_triangle y w z
  have t := dist_triangle y z 0
  simp only [dist_zero_right] at t
  linarith

end ExactContacts.Radial
