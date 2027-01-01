import ChargeLimit.ResponsePath
import ChargeLimit.ResponseVelocity
import ChargeLimit.ResponseForms

/-! The two loop secants only require the first-order tangent at the vacuum. -/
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

theorem tangent_secants (hc : IsCutoff c) (k : Tree.Tangent P A) :
    Tendsto (loopSecant c P) (𝓝[≠] 0) (𝓝 (gaugeForm c N A A / 2)) ∧
    Tendsto (signedSecant c P) (𝓝[≠] 0) (𝓝 (signedForm c N A A / 2)) := by
  have hd := read_deriv k
  have hp : data (P 0) = 0 := by rw [k.cold,read_one]
  have hh := (reread k).filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  constructor
  · apply (SecondVariation.path (gauge_smooth hc N) (gauge_zero hc N) hp hd).congr'
    filter_upwards [hh] with t ht
    rw [gaugePotential,gaugePotential,ht,coarse_zero,loopSecant]
  apply (SecondVariation.path (signed_smooth hc N) (signed_zero hc N) hp hd).congr'
  filter_upwards [hh] with t ht
  rw [signedPotential,signedPotential,ht,coarse_zero,signedSecant]

theorem insensitive (hc : IsCutoff c) (hP : Thermal.Model.Smooth P)
    (h : SmoothPath P) (k : Tree.Tangent P A) :
    response c P = gaugeForm c N A A / 2 ∧
    response c P - Thermal.Vacuum.curvature (opposite N) P = signedForm c N A A / 2 := by
  have hh := formula hc hP h k
  have ht := tangent_secants hc k
  exact ⟨tendsto_nhds_unique hh.geometry ht.1,tendsto_nhds_unique hh.determinant ht.2⟩

end ChargeLimit.Fluctuation
