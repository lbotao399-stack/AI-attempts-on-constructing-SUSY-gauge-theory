import ChargeLimit.JetLogExchange

/-! Smooth coarse paths and readback into real coordinates at the vacuum. -/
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

def SmoothPath (P : ℝ → GaugeField N) : Prop :=
  ∀ e : Edge N, ContDiffAt ℝ ∞ (fun t => (P t e).val) 0

lemma lifted_path (A : Tree.Links N) : SmoothPath (Tree.lift A) := by
  intro e
  have hs : ContDiff ℝ ∞ (fun t : ℝ => t • (fun a => A a e.2 e.1)) :=
    contDiff_id.smul contDiff_const
  have hh := ((Bounds.links_all ∞).comp hs).contDiffAt (x:=(0:ℝ))
  apply hh.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    dsimp only [Function.comp_apply]
    rw [← Gibbs.ray]
    rfl

lemma smooth_read (h : SmoothPath P) (h0 : P 0 = 1) :
    ContDiffAt ℝ ∞ (fun t => data (P t)) 0 := by
  refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun d => contDiffAt_pi.mpr fun x => ?_
  have hv : ContDiffAt ℝ ∞ Chart.Coordinates.ambient (P 0 (x,d)).val := by
    rw [h0]
    exact Chart.Coordinates.ambient_smooth.of_le le_top
  exact (contDiff_apply ℝ _ a).contDiffAt.comp 0 (hv.comp 0 (h (x,d)))

lemma in_range (k : Tree.Tangent P A) :
    ∀ᶠ t : ℝ in 𝓝 0, linkSq chord (P t) < T.radius ∧ 0 < pf (P t) :=
  (Laplace.tendsto_cold k).eventually (near T N)

end ChargeLimit.Fluctuation
