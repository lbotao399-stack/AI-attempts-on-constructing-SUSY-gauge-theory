import ChargeLimit.ResponseGauge
import ChargeLimit.ResponseGrad
import ChargeLimit.ResponseTangent

/-! Finite gauge invariance and the identity for the two actual quadratic forms. -/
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

lemma signed_invariance (r : Lattice N → SU2) (h : linkSq chord V < T.radius)
    (hr : linkSq chord (gaugeTransform r V) < T.radius) :
    signedLoop c (gaugeTransform r V) = signedLoop c V := by
  have hs := Thermal.Signed.supported L.valid (positive T h 0).ne'
  rw [signedLoop,signedLoop,gauge_invariance T r h hr,pf,pf,gluino_gauge _ _ _ hs,
    Matrix.mul_zero,Matrix.zero_mul]

private lemma halve {a b : ℝ} (h : a/2 = b/2) : a = b := by linarith

theorem gauge_identity (hc : IsCutoff c) (A : Tree.Links N) (w : SiteColour N) :
    gaugeForm c N (A + gradient w) (A + gradient w) = gaugeForm c N A A ∧
    signedForm c N (A + gradient w) (A + gradient w) = signedForm c N A A := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  have k := Tree.lifted A
  have l := grad_tangent k w
  have ha := tangent_secants hc k
  have hb := tangent_secants hc l
  have hh := ((in_range T k).and (in_range T l)).filter_mono
    (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  constructor
  · apply halve
    refine tendsto_nhds_unique hb.1 (ha.1.congr' ?_)
    filter_upwards [hh] with t ht
    rw [loopSecant,loopSecant,perturb,gauge_invariance T _ ht.1.1 ht.2.1]
  apply halve
  refine tendsto_nhds_unique hb.2 (ha.2.congr' ?_)
  filter_upwards [hh] with t ht
  rw [signedSecant,signedSecant,perturb,signed_invariance T _ ht.1.1 ht.2.1]

end ChargeLimit.Fluctuation
