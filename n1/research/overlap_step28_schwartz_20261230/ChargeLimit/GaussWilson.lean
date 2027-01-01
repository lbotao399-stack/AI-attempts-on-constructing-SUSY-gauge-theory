import ChargeLimit.GaussTheorem

/-! The half log determinant and the opposite sign of the cutoff product in the fixed-boundary correction. -/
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

open Asymptotic.Gaussian (determinant standard)

def gaugeLoop (c : SU2 → ℝ) (V : GaugeField N) :=
  Real.log (determinant (energy V)) / 2 - Real.log (amplitude c V 1)

def signedLoop (c : SU2 → ℝ) (V : GaugeField N) :=
  gaugeLoop c V - Real.log (pf V)

theorem positive_det (h : linkSq chord V < T.radius) :
    0 < determinant (energy V) :=
  (Asymptotic.Gaussian.evaluate (phase T h).some).1

theorem explicit (h : linkSq chord V < T.radius) :
    coefficient c V =
      amplitude c V 1 * standard (Free N) / Real.sqrt (determinant (energy V)) := by
  rw [coefficient,(Asymptotic.Gaussian.evaluate (phase T h).some).2,mul_div_assoc]

lemma log_coefficient (h : linkSq chord V < T.radius) :
    Real.log (coefficient c V) = Real.log (standard (Free N)) - gaugeLoop c V := by
  obtain ⟨P⟩ := phase T h
  rw [coefficient,Real.log_mul (support T h).ne' P.integral_pos.ne',Asymptotic.Gaussian.log_mass P,gaugeLoop]
  ring

lemma relative (h : linkSq chord V < T.radius) :
    correction c V = 4 * (gaugeLoop c V - gaugeLoop c (1:GaugeField N)) := by
  rw [correction,log_coefficient T h,log_coefficient T (zero T N)]
  ring

lemma signed_relative (h : linkSq chord V < T.radius) (hp : 0 < pf V) :
    signedCorrection c V = 4 * (signedLoop c V - signedLoop c (1:GaugeField N)) := by
  rw [separation T h hp,relative T h,signedLoop,signedLoop]
  ring

end ChargeLimit.Fluctuation
