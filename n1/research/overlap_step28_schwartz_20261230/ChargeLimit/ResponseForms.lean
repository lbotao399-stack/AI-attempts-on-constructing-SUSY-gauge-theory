import ChargeLimit.ResponseSmooth
import ChargeLimit.ResponseDiagonal

/-! Two genuine symmetric bilinear forms giving the gauge and signed diagonal responses. -/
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

open SecondVariation (read linear stationary)

def gaugeForm (c : SU2 → ℝ) (N : ℕ+) := hessian (gaugePotential (N:=N) c) 0
def signedForm (c : SU2 → ℝ) (N : ℕ+) := hessian (signedPotential (N:=N) c) 0

lemma ray_gauge (hc : IsCutoff c) (A : Tree.Links N) :
    Tendsto (read (gaugePotential c) A) (𝓝[≠] 0) (𝓝 (response c (Tree.lift A))) := by
  apply (explicit_rays hc A).geometry.congr
  intro t
  rw [SecondVariation.read,gaugePotential,gaugePotential,coarse_zero,coarse,Gibbs.ray,loopSecant]

lemma ray_signed (hc : IsCutoff c) (A : Tree.Links N) :
    Tendsto (read (signedPotential c) A) (𝓝[≠] 0)
      (𝓝 (response c (Tree.lift A) - Thermal.Vacuum.curvature (opposite N) (Tree.lift A))) := by
  apply (explicit_rays hc A).determinant.congr
  intro t
  rw [SecondVariation.read,signedPotential,signedPotential,coarse_zero,coarse,Gibbs.ray,signedSecant]

lemma gauge_zero (hc : IsCutoff c) (N : ℕ+) : fderiv ℝ (gaugePotential (N:=N) c) 0 = 0 :=
  stationary (gauge_smooth hc N) fun A => ⟨_,ray_gauge hc A⟩

lemma signed_zero (hc : IsCutoff c) (N : ℕ+) : fderiv ℝ (signedPotential (N:=N) c) 0 = 0 :=
  stationary (signed_smooth hc N) fun A => ⟨_,ray_signed hc A⟩

theorem diagonal (hc : IsCutoff c) (A : Tree.Links N) :
    gaugeForm c N A A / 2 = response c (Tree.lift A) ∧
    signedForm c N A A / 2 =
      response c (Tree.lift A) - Thermal.Vacuum.curvature (opposite N) (Tree.lift A) :=
  ⟨(linear (gauge_smooth hc N) (ray_gauge hc A)).2,
    (linear (signed_smooth hc N) (ray_signed hc A)).2⟩

theorem symmetric (hc : IsCutoff c) (A B : Tree.Links N) :
    gaugeForm c N A B = gaugeForm c N B A ∧ signedForm c N A B = signedForm c N B A :=
  ⟨(gauge_smooth hc N).isSymmSndFDerivAt (by norm_num) A B,
    (signed_smooth hc N).isSymmSndFDerivAt (by norm_num) A B⟩

end ChargeLimit.Fluctuation
