import ChargeLimit.SealSetup
import ChargeLimit.ResponseWard
import ChargeLimit.ToneBound

/-! At finite coupling the true Schur-subtracted logarithmic quadratic variation depends only on the coarse velocity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}

namespace Setup

variable (T : Setup c)
include T

theorem coarse_path (hb : 0 < β) (k : Tree.Tangent P A) :
    Tendsto (fun t => (Real.log (TreeHaar.density β c (1:GaugeField N)) -
      Real.log (TreeHaar.density β c (P t))) / t^2)
      (𝓝[≠] 0) (𝓝 (hessian (coarseFree β c) 0 A A / 2)) := by
  have hp : Chart.Coordinates.data (P 0) = 0 := by rw [k.cold,Fluctuation.read_one]
  have hh := (Fluctuation.reread k).filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  apply (SecondVariation.path (T.fit.regular T.profile β N)
    (T.fit.stationary T.profile hb N) hp (Fluctuation.read_deriv k)).congr'
  filter_upwards [hh] with t ht
  rw [coarseFree,coarseFree,show Tree.lift (Chart.Coordinates.data (P t)) 1 = P t from ht,
    show Tree.lift (0:Tree.Links N) 1 = 1 from Fluctuation.coarse_zero N]
  ring

theorem variation (hb : 0 < β) (k : Tree.Tangent P A) :
    Tendsto (rateShift β c P) (𝓝[≠] 0) (𝓝 (actual β c N A A / 2)) := by
  have he := (T.coarse_path hb k).sub ((Optimum.minimum_limit k).const_mul (β/4))
  have hq : classical N A A = Tree.effective A/8 := optimum_cost T.L A
  have ht : actual β c N A A / 2 =
      hessian (coarseFree β c) 0 A A / 2 - β/4 * (Tree.effective A / 4) := by
    change (hessian (coarseFree β c) 0 A A - β * classical N A A) / 2 = _
    rw [hq]
    ring
  rw [ht]
  apply he.congr
  intro t
  rw [rateShift,Laplace.rate]
  field_simp

end Setup

end ChargeLimit.BoxLaw
