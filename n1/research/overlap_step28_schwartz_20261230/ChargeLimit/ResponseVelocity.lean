import ChargeLimit.ResponseChart

/-! The inverse ordered chart recovers the real velocity of any differentiable link path. -/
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

lemma read_one (N : ℕ+) : data (1:GaugeField N) = 0 := by
  funext a d x
  exact congrFun Chart.Coordinates.log_one a

lemma read_link {f : ℝ → SU2} {v : Tree.Vec} (h : Tree.Path f v) :
    HasDerivAt (fun t => Chart.Coordinates.log (f t)) v 0 := by
  have ha {g : ℝ → SU2} (hg : Tree.Path g v) :
      HasDerivAt (fun t => Chart.Coordinates.log (g t))
        (fderiv ℝ ambient 1 (Tree.gen v)) 0 := by
    have he : HasFDerivAt ambient (fderiv ℝ ambient 1) (g 0).val := by
      rw [hg.initial]
      exact (Chart.Coordinates.ambient_smooth.differentiableAt (by simp)).hasFDerivAt
    exact he.comp_hasDerivAt 0 hg.matrix
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hh : HasDerivAt (fun t => Chart.Coordinates.log (Tree.chart v t)) v 0 := by
    apply hv.congr_of_eventuallyEq
    have ht := hv.continuousAt.tendsto
    rw [zero_smul] at ht
    filter_upwards [ht.eventually Chart.Coordinates.read_link] with t ht
    rw [← Chart.scaled]
    exact ht
  exact (ha h).congr_deriv ((ha (Tree.realize v)).unique hh)

lemma read_deriv (k : Tree.Tangent P A) : HasDerivAt (fun t => data (P t)) A 0 := by
  refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun d => hasDerivAt_pi.mpr fun x => ?_
  exact hasDerivAt_pi.mp (read_link (k x d)) a

lemma reread (k : Tree.Tangent P A) : ∀ᶠ t : ℝ in 𝓝 0, coarse (data (P t)) = P t := by
  have ht := Laplace.tendsto_cold k
  have he (e : Edge N) := ((continuous_apply e).continuousAt.tendsto.comp ht).eventually
    Chart.Coordinates.link_read
  filter_upwards [eventually_all.mpr he] with t h
  exact funext h

end ChargeLimit.Fluctuation
