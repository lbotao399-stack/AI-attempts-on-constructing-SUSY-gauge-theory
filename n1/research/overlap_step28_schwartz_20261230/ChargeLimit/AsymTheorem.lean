import ChargeLimit.AsymLimit

/-! One common Haar normalization for all phases and continuous signed amplitudes at a given finite product. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

theorem prefactor (E : Type) [Fintype E] :
    ∃ J : ℝ, 0 < J ∧ ∀ (A q : Links E → ℝ), Nonempty (Phase A) → Continuous q →
    0 < gaussianMass A ∧
    Tendsto (fun β : ℝ => (Real.sqrt β)^(Fintype.card E * 3) * Real.exp (β*A 1) *
      ∫ x, q x * Real.exp (-β * A x) ∂law E)
      atTop (𝓝 (J * q 1 * gaussianMass A)) := by
  obtain ⟨D⟩ := window E
  refine ⟨D.w 0,D.live,fun A q hp hq => ?_⟩
  obtain ⟨P⟩ := hp
  refine ⟨P.integral_pos,?_⟩
  rw [← dimension]
  exact D.laplace P hq

end ChargeLimit.Asymptotic
