import ChargeLimit.ResponseIdentity
import ChargeLimit.ResponseDivergence

/-! The full Ward null space includes every exact colour gradient, in either argument. -/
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

theorem gradients (hc : IsCutoff c) (A : Tree.Links N) (w : SiteColour N) :
    gaugeForm c N A (gradient w) = 0 ∧ signedForm c N A (gradient w) = 0 ∧
    gaugeForm c N (gradient w) A = 0 ∧ signedForm c N (gradient w) A = 0 := by
  have hz := gauge_identity hc 0 w
  simp only [zero_add,map_zero] at hz
  have hg := gauge_identity hc A w
  have hs := symmetric hc (gradient w) A
  simp only [map_add,add_apply,hz.1,hz.2,hs.1,hs.2] at hg
  rw [hs.1,hs.2]
  exact ⟨by linarith [hg.1],by linarith [hg.2],by linarith [hg.1],by linarith [hg.2]⟩

theorem transverse (hc : IsCutoff c) (A : Tree.Links N) (x : Lattice N) (a : Fin 3) :
    divergence (gaugeForm c N) A x a = 0 ∧ divergence (signedForm c N) A x a = 0 := by
  rw [divergence_eq,divergence_eq]
  have h := gradients hc A (spike x a)
  exact ⟨h.1,h.2.1⟩

end ChargeLimit.Fluctuation
