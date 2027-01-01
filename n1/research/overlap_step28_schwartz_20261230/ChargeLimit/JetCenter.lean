import ChargeLimit.JetPath
import ChargeLimit.JetSlots

/-! Smoothness of the globally selected minimum along the given path. -/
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

lemma coordinates_smooth (L : Bounds c) (h : SmoothPath P) (h0 : P 0 = 1) :
    ContDiffAt ℝ ∞ (fun t => L.lift 0 (data (P t))) 0 := by
  have hm : ‖data (P 0)‖ < L.margin := by
    have hu : data (P 0) = 0 := by
      rw [h0]
      funext a d x
      exact congrFun Chart.Coordinates.log_one a
    rw [hu,norm_zero]
    exact L.margin_pos
  exact (L.smooth_lift L.zero_le hm).comp (f:=fun t => data (P t)) 0 (smooth_read h h0)

include T in
lemma center_smooth (h : SmoothPath P) (k : Tree.Tangent P A) (e : Edge (N*2)) :
    ContDiffAt ℝ ∞ (fun t => (fill (P t) (center (P t)) e).val) 0 := by
  have hh := coordinates_smooth L h k.cold
  have he : ContDiffAt ℝ ∞ (fun t a => L.lift 0 (data (P t)) (e,a)) 0 :=
    contDiffAt_pi.mpr fun a => (contDiff_apply ℝ _ (e,a)).contDiffAt.comp 0 hh
  apply ((Bounds.links_all ∞).contDiffAt.comp 0 he).congr_of_eventuallyEq
  filter_upwards [in_range T k] with t ht
  rw [identify T ht.1]
  rfl

include T in
lemma moved_smooth (h : SmoothPath P) (k : Tree.Tangent P A) (M : Env (Free N)) :
    ContDiffAt ℝ ∞ (fun y : ℝ × Env (Free N) => moved (P y.1) y.2) (0,M) :=
  contDiffAt_pi.mpr fun e => ((center_smooth T h k e).comp (f:=Prod.fst) ((0:ℝ),M) contDiffAt_fst).mul
    ((factor_smooth e).comp contDiff_snd).contDiffAt

end ChargeLimit.Fluctuation
