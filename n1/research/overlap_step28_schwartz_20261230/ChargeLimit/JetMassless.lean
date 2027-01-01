import ChargeLimit.JetGaugeLimit

/-! Exact massless shift at both orders with the fixed Berezin orientation. -/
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

open Thermal
open Thermal.Vacuum (secant curvature)

def signedRateShift (β : ℝ) (c : SU2 → ℝ) (P : ℝ → GaugeField N) (t : ℝ) :=
  β/4 * (Thermal.Vacuum.cost β c (P t) - Optimum.minimum (P t)) / t^2

def signedShift (β : ℝ) (c : SU2 → ℝ) (P : ℝ → GaugeField N) (A : Tree.Links N) :=
  β/4 * (Thermal.Vacuum.coefficient β c P - Tree.effective A/4)

def signedSecant (c : SU2 → ℝ) (P : ℝ → GaugeField N) (t : ℝ) :=
  (signedLoop c (P t) - signedLoop c (1:GaugeField N)) / t^2

lemma signed_value (hc : IsCutoff c) (hP : Thermal.Model.Smooth P) (k : Tree.Tangent P A)
    (hb : 0 < β) :
    signedShift β c P A = shift β c P A - curvature (opposite N) P := by
  rw [signedShift,shift,Thermal.Vacuum.exact_coefficient hc hP k hb]
  field_simp
  ring

lemma signed_secant (c : SU2 → ℝ) (P : ℝ → GaugeField N) (t : ℝ) :
    signedSecant c P t = loopSecant c P t - secant P t := by
  rw [signedSecant,signedLoop,signedLoop,loopSecant,secant,Thermal.Vacuum.logPf,
    Thermal.Vacuum.logPf,pf,pf]
  ring

lemma signed_rate {t : ℝ} (h : linkSq chord (P t) < T.radius) (hp : 0 < pf (P t))
    (hb : 0 < β) :
    signedRateShift β c P t = rateShift β c P t - secant P t := by
  rw [signedRateShift,rateShift,div_mul_eq_mul_div, signed_split T h hp hb,
    secant,Thermal.Vacuum.logPf,Thermal.Vacuum.logPf,pf,pf]
  ring

end ChargeLimit.Fluctuation
