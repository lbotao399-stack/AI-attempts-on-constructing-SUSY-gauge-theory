import ChargeLimit.ResponseChart

/-! Exact gauge invariance of the uncut minimum and the finite-temperature gauge rate. -/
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

open scoped ContDiff
open Chart.Coordinates (data)
open LocalHaar (Env entry)
open Thermal.Model (Fields)
open ThermalJet (Regular Moving Expansion changeLog)
variable {P : ℝ → GaugeField N} {A : Tree.Links N}

open Asymptotic.Gaussian (matrix determinant Axis basis)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ψ : X → GaugeField N} {a : X}

open Chart (hessian diag line)
open Thermal.Vacuum (logPf)
open Chart.Coordinates (parametrize ambient)

lemma minimum_gauge_le (r : Lattice N → SU2) (V : GaugeField N) :
    Optimum.minimum (gaugeTransform r V) ≤ Optimum.minimum V := by
  obtain ⟨U,h⟩ := Optimum.minimize V
  obtain ⟨W,k⟩ := Optimum.minimize (gaugeTransform r V)
  rw [← h.value,← k.value,← Forest.gauge_wilson U (TreeHaar.cell r)]
  apply k.2
  rw [TreeHaar.cell_links,h.1]

theorem minimum_gauge (r : Lattice N → SU2) (V : GaugeField N) :
    Optimum.minimum (gaugeTransform r V) = Optimum.minimum V := by
  have hh : gaugeTransform r⁻¹ (gaugeTransform r V) = V := by
    funext e
    simp only [gaugeTransform,Pi.inv_apply]
    group
  apply le_antisymm (minimum_gauge_le r V)
  simpa only [hh] using minimum_gauge_le r⁻¹ (gaugeTransform r V)

lemma rate_gauge (hc : IsCutoff c) (r : Lattice N → SU2) (V : GaugeField N) (β : ℝ) :
    Laplace.rate β c (gaugeTransform r V) = Laplace.rate β c V := by
  rw [Laplace.rate,TreeHaar.invariant r β hc]
  rfl

lemma gauge_invariance (r : Lattice N → SU2) (h : linkSq chord V < T.radius)
    (hr : linkSq chord (gaugeTransform r V) < T.radius) :
    gaugeLoop c (gaugeTransform r V) = gaugeLoop c V := by
  have he := gauge_loop T hr
  simp_rw [rate_gauge L.valid,minimum_gauge] at he
  exact sub_left_injective
    (tendsto_nhds_unique he (gauge_loop T h))

end ChargeLimit.Fluctuation
