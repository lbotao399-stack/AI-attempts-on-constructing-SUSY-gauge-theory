import ChargeLimit.VacuumRotation
import ChargeLimit.VacuumTaylor

/-! Second variations of the actual massless Pfaffian along cold paths. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Vacuum
open Laplace (point Ambient)
open Tree (Tangent)
open Model (Smooth)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

lemma smooth (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) (cut : Lattice N) :
    ContDiffAt ℝ 2 (fun t => logPf cut (P t)) 0 := by
  have h : ContDiff ℝ 2 (fun t => point (P t)) := contDiff_pi.mpr hP
  have hf : ContDiffAt ℝ 2 (potential cut) (point (P 0)) := by
    rw [k.cold]
    exact regularity cut 2
  apply (hf.comp 0 h.contDiffAt).congr_of_eventuallyEq
  filter_upwards [Signed.regular hc k] with t hr
  simp only [Function.comp_apply,potential,logPf,factor_value cut hr]

def curvature (cut : Lattice N) (P : ℝ → GaugeField N) :=
  iteratedDeriv 2 (fun t => logPf cut (P t)) 0 / 2

def secant (P : ℝ → GaugeField N) (t : ℝ) :=
  (logPf (opposite N) (P t) - logPf (opposite N) 1) / t^2

theorem variation (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Tendsto (secant P) (𝓝[≠] 0) (𝓝 (curvature (opposite N) P)) := by
  have h := quadratic (smooth hc hP k (opposite N)) (stationary hc k (opposite N))
  simp only [k.cold] at h
  exact h

open scoped ComplexOrder

theorem near (hc : IsCutoff c) (k : Tangent P A) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < (gluinoIntegral (opposite N) (P t) 0 0).re :=
  (Signed.positive hc k).mono fun _ h => (Complex.lt_def.mp h).1

theorem support (hc : IsCutoff c) (k : Tangent P A) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ β : ℝ, 0 < Signed.density β c (P t) := by
  filter_upwards [near hc k,Model.positive hc k] with t ht h β
  exact mul_pos (h β) ht

end Vacuum

end ChargeLimit.Thermal
