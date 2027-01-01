import ChargeLimit.LoopReading
import ChargeLimit.JointEstimate

/-! A single period-independent Taylor estimate on the true gauge correction and its secants. -/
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

theorem branch_expansion (L : Bounds c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N), ‖A‖ ≤ δ →
      |branch L A - jointCost c (0:Chart.Field N) - gaugeForm c N A A / 2| ≤
        C * ‖A‖ * Forest.mass A := by
  obtain ⟨δ,C,hd,hc,h⟩ := branch_cubic L
  refine ⟨δ,C,hd,hc,?_⟩
  intro N A hA
  rw [← identify_leading L.valid]
  exact h _ hA

theorem gauge_cubic (hc : IsCutoff c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N), Forest.mass A < δ →
      |gaugeLoop c (Tree.lift A 1) - gaugeLoop c (1:GaugeField N) - gaugeForm c N A A / 2| ≤
        C * ‖A‖ * Forest.mass A := by
  obtain ⟨δ,C,hd,hc',h⟩ := coarse_estimate hc
  refine ⟨δ,C,hd,hc',?_⟩
  intro N A hA
  have he := h _ hA
  rw [gaugePotential,gaugePotential,Fluctuation.coarse_zero,identify_leading hc] at he
  exact he

theorem gauge_ray (hc : IsCutoff c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N) (t : ℝ), t ≠ 0 →
      t^2 * Forest.mass A < δ →
      |(gaugeLoop c (Tree.lift A t) - gaugeLoop c (1:GaugeField N)) / t^2 -
        gaugeForm c N A A / 2| ≤ C * (|t| * ‖A‖) * Forest.mass A := by
  obtain ⟨δ,C,hd,hc',h⟩ := secants hc
  refine ⟨δ,C,hd,hc',?_⟩
  intro N A t ht ha
  have he := h A t ht ha
  rw [SecondVariation.read,gaugePotential,gaugePotential,Fluctuation.coarse_zero,coarse,
    Gibbs.ray,identify_leading hc] at he
  exact he

end ChargeLimit.FreeHessian
