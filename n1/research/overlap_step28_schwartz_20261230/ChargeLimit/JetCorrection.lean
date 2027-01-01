import ChargeLimit.JetPath

/-! Exact conversions for the logarithmic quadratic secants, before either limit. -/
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

def rateShift (β : ℝ) (c : SU2 → ℝ) (P : ℝ → GaugeField N) (t : ℝ) :=
  β/4 * (Laplace.rate β c (P t) - Optimum.minimum (P t)) / t^2

def shift (β : ℝ) (c : SU2 → ℝ) (P : ℝ → GaugeField N) (A : Tree.Links N) :=
  β/4 * (Thermal.Model.coefficient β c P - Tree.effective A/4)

def loopSecant (c : SU2 → ℝ) (P : ℝ → GaugeField N) (t : ℝ) :=
  (gaugeLoop c (P t) - gaugeLoop c (1:GaugeField N)) / t^2

lemma scaled_pos (h : linkSq chord V < T.radius) (hb : 0 < β) : 0 < scaled β c V := by
  rw [unscaled β L.valid]
  exact mul_pos (mul_pos (pow_pos (Real.sqrt_pos.mpr hb) _) (Real.exp_pos _)) (positive T h β)

lemma convert_rate (k : Tree.Tangent P A) {t : ℝ} (h : linkSq chord (P t) < T.radius)
    (hb : 0 < β) :
    changeLog (fun s => scaled β c (P s)) t = rateShift β c P t := by
  rw [changeLog,k.cold,rateShift,div_mul_eq_mul_div, difference T h hb]
  ring

lemma convert_loop (D : Asymptotic.Window (Free N)) (k : Tree.Tangent P A) {t : ℝ}
    (h : linkSq chord (P t) < T.radius) :
    changeLog (fun s => D.w 0 * coefficient c (P s)) t = loopSecant c P t := by
  rw [changeLog,k.cold,Real.log_mul D.live.ne' (coefficient_pos T (zero T N)).ne',
    Real.log_mul D.live.ne' (coefficient_pos T h).ne',log_coefficient T (zero T N),
    log_coefficient T h,loopSecant]
  ring

end ChargeLimit.Fluctuation
