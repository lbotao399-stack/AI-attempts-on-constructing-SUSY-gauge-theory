import ChargeLimit.FluctPhase

/-! Recenter the entire Haar partition at the classical minimum and apply the compact prefactor theorem. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

def scaled (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  (Real.sqrt β)^dim (Free N) * Real.exp (β * (Optimum.minimum V / 4)) *
    Laplace.partition β c V

theorem translate (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    Laplace.partition β c V =
      ∫ F, amplitude c V F * Real.exp (-β * energy V F) ∂law (Free N) := by
  unfold Laplace.partition
  conv_lhs =>
    rw [← (Haar.left (center V)).map_eq,integral_map (Haar.left (center V)).measurable.aemeasurable
      (Laplace.int_cont β hc V).aestronglyMeasurable]
  rfl

theorem asymptotic (D : Asymptotic.Window (Free N)) (h : linkSq chord V < T.radius) :
    Tendsto (fun β => scaled β c V) atTop (𝓝 (D.w 0 * coefficient c V)) := by
  obtain ⟨P⟩ := phase T h
  have he := D.laplace P (amplitude_cont L.valid V)
  rw [origin,mul_assoc (D.w 0)] at he
  exact he.congr' (Eventually.of_forall fun β => by dsimp only; rw [scaled,translate β L.valid])

theorem unscaled (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    scaled β c V =
    (Real.sqrt β)^dim (Free N) *
      Real.exp (β * (Optimum.minimum V/4 - (Force.faces N).card)) * TreeHaar.density β c V := by
  rw [Laplace.exact_density β hc,scaled]
  conv_rhs => rw [← mul_assoc,mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
  rw [show β * (Optimum.minimum V / 4 - (Force.faces N).card) + β * (Force.faces N).card =
    β * (Optimum.minimum V / 4) by ring]

end ChargeLimit.Fluctuation
