import ChargeLimit.LoopLift

/-! Transfer the uniform error to the genuine one-loop coefficient near the global minimum. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

open TraceBound (rows cols)

variable {P : ℝ}

open Chart.Coordinates (classical data)
open Fluctuation (gaugeLoop gaugeForm)

open Chart.Bounds.Modulus (budget budget_pos opt_bound)
open Chart.Coordinates (total_nonneg total_smul total_norm)
open Fluctuation (coarse gaugePotential)

lemma leading_smul (c : SU2 → ℝ) (A : Tree.Links N) (t : ℝ) :
    leading c (t • A) = t^2 * leading c A := by
  have he : Chart.encode (Forest.optimum N (t • A)) =
      t • Chart.encode (Forest.optimum N A) := by rw [map_smul]; rfl
  rw [leading,leading,he]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem coarse_estimate (hc : IsCutoff c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N), Forest.mass A < δ →
      |gaugePotential c A - gaugePotential c (0:Tree.Links N) - leading c A| ≤
        C * ‖A‖ * Forest.mass A := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control D
  obtain ⟨a,C,ha,hc',h⟩ := branch_cubic D
  obtain ⟨δ,hd,k⟩ := Chart.Coordinates.total_small T.radius_pos ha
  refine ⟨δ,C,hd,hc',fun A hA => ?_⟩
  obtain ⟨hw,he,hv⟩ := k A hA
  rw [gaugePotential,gaugePotential,Fluctuation.coarse_zero,coarse,loop_value T hv,he,loop_zero D]
  exact h A hw.le

end ChargeLimit.FreeHessian
