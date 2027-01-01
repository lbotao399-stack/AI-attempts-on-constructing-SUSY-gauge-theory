import ChargeLimit.PanelRemainder
import ChargeLimit.ColdCenter

/-! The negative logarithm of the local cutoff is smooth in a fixed ball with stationary origin. -/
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

def localCut (c : SU2 → ℝ) (b : Box) := -Real.log (c (Chart.loop b))

lemma cut_near (hc : IsCutoff c) : ∀ᶠ b in 𝓝 (0:Box), ContDiffAt ℝ ∞ (localCut c) b := by
  obtain ⟨K⟩ := Force.collar hc
  have h := K.smooth.comp (Chart.Bounds.trace_all ∞)
  have hp : (K.k ∘ Chart.trace) (0:Box) ≠ 0 := by
    rw [Function.comp_apply,Chart.trace,← K.eq,Chart.loop_zero]
    exact hc.one.ne'
  filter_upwards [h.continuous.continuousAt.eventually_ne hp] with b hb
  unfold localCut
  simp only [K.eq]
  exact (h.contDiffAt.log hb).neg

lemma cut_flat (hc : IsCutoff c) (u : Box) : fderiv ℝ (localCut c) 0 u = 0 := by
  have hs : ContDiffAt ℝ 2 (localCut c) (line 0 u 0) := by
    rw [Chart.start]
    exact (cut_near hc).self_of_nhds.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))
  have hd := Chart.first hs
  rw [Chart.start] at hd
  apply hd.unique
  have h := (Chart.Bounds.flat_atom hc 1 u).sub (Chart.Bounds.flat_atom hc 0 u)
  rw [sub_zero] at h
  convert! h using 1
  funext s
  simp only [Pi.sub_apply,Chart.atom,line,zero_add,localCut]
  ring

end ChargeLimit.FreeHessian
