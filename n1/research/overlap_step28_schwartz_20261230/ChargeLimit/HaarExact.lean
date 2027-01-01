import ChargeLimit.HaarPull

/-! An exact formula for the chart density divided by its value at the identity. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

namespace Regular.Core
variable {P : Regular E} (D : P.Core)

lemma window_integrable (hu : u ∈ P.U) : Integrable (D.window u) (law E) :=
  ((D.kernel_fixed hu).integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
    measurableSet_closedBall

lemma window_mass (u : Space E) : (∫ x, D.window u x ∂law E) = D.raw u := by
  rw [window,integral_indicator measurableSet_closedBall]; rfl

theorem density_jac (hu : u ∈ P.U) (ht : put u ∈ closedBall (1:Links E) D.d) :
    D.density u = D.density 0 * jac (put u) u := by
  have he : D.raw u = D.raw 0 * jac (put u) u := by
    rw [← D.window_mass,← D.window_mass]
    conv_lhs =>
      rw [← (Haar.left (put u)).map_eq,integral_map (Haar.left (put u)).measurable.aemeasurable
        (by rw [(Haar.left (put u)).map_eq]; exact (D.window_integrable hu).aestronglyMeasurable)]
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall (D.pull hu ht))
  rw [density,density,he]
  ring

theorem exact_density {f : Links E → ℝ} (hf : Continuous f) (hs : D.Local f) :
    (∫ x, f x ∂law E) = D.density 0 *
      ∫ u in P.U, jac (put u) u * f (put u) := by
  rw [D.formula hf hs,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro u hu
  by_cases he : f (put u) = 0
  · simp [he]
  change D.density u * f (put u) = D.density 0 * (jac (put u) u * f (put u))
  rw [D.density_jac hu (hs _ he),mul_assoc]

end Regular.Core

end ChargeLimit.LocalHaar
