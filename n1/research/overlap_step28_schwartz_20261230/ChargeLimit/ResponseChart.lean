import ChargeLimit.TraceComparison

/-! Real coarse coordinates and smooth matrix fields for the first corrections. -/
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

def coarse (A : Tree.Links N) := Tree.lift A 1

@[simp] lemma coarse_zero (N : ℕ+) : coarse (0:Tree.Links N) = 1 := by
  funext e
  exact Chart.link_zero

lemma coarse_cont (N : ℕ+) : Continuous (coarse (N:=N)) := by
  refine continuous_pi fun e => Chart.Coordinates.link_continuous.comp ?_
  refine continuous_pi fun a => ?_
  fun_prop

lemma coarse_point (N : ℕ+) : ContDiff ℝ ∞ (fun A : Tree.Links N => Laplace.point (coarse A)) := by
  refine contDiff_pi.mpr fun e => (Bounds.links_all ∞).comp ?_
  exact contDiff_pi.mpr fun a => ((contDiff_apply ℝ _ e.1).comp
    (contDiff_apply ℝ _ e.2)).comp (contDiff_apply ℝ _ a)

lemma readback (N : ℕ+) : ∀ᶠ A : Tree.Links N in 𝓝 0, data (coarse A) = A := by
  obtain ⟨a,C,ha,_,h⟩ := parametrize
  filter_upwards [closedBall_mem_nhds (0:Tree.Links N) ha] with A hA
  rw [mem_closedBall,dist_zero_right] at hA
  exact (h A hA).1

lemma range_coarse (N : ℕ+) : ∀ᶠ A : Tree.Links N in 𝓝 0,
    linkSq chord (coarse A) < T.radius ∧ 0 < pf (coarse A) :=
  ((coarse_cont N).tendsto 0).eventually (by rw [coarse_zero]; exact near T N)

end ChargeLimit.Fluctuation
