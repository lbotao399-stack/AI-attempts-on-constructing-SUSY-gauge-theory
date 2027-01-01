import ChargeLimit.BoxCompare
import ChargeLimit.GaussWilson

/-! The error in the physical logarithmic difference and the exact cancellation of the massless Pfaffian. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

open Fluctuation (gaugeLoop signedLoop pf)
open Asymptotic (Window)

def deviation (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  β/4 * (Laplace.rate β c V - Optimum.minimum V) -
    (gaugeLoop c V - gaugeLoop c (1:GaugeField N))

def signedDeviation (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  β/4 * (Thermal.Vacuum.cost β c V - Optimum.minimum V) -
    (signedLoop c V - signedLoop c (1:GaugeField N))

lemma cancel (h : linkSq chord V < T.radius) (hp : 0 < pf V) (hb : 0 < β) :
    signedDeviation β c V = deviation β c V := by
  rw [signedDeviation,deviation,signedLoop,signedLoop]
  linarith only [Fluctuation.signed_split T h hp hb]

def residual (W : Window (Free N)) (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  Real.log (scaled β c V) - Real.log (centerMass W (energy V) (amplitude c V))

lemma log_center (W : Window (Free N)) (h : linkSq chord V < T.radius) :
    Real.log (centerMass W (energy V) (amplitude c V)) =
    Real.log (W.w 0) + Real.log (Asymptotic.Gaussian.standard (Free N)) - gaugeLoop c V := by
  rw [centerMass,mul_assoc,← Fluctuation.coefficient,Real.log_mul W.live.ne'
    (Fluctuation.coefficient_pos T h).ne',Fluctuation.log_coefficient T h,← add_sub_assoc]

lemma subtract (W : Window (Free N)) (h : linkSq chord V < T.radius) (hb : 0 < β) :
    deviation β c V = residual W β c (1:GaugeField N) - residual W β c V := by
  rw [deviation,residual,residual,log_center T W (Fluctuation.zero T N),log_center T W h]
  linarith only [Fluctuation.difference T h hb]

end ChargeLimit.Saddle
