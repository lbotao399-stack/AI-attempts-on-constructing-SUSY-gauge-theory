import ChargeLimit.TurnDomain
import ChargeLimit.TurnDifferential
import ChargeLimit.RelativeAnalytic
import ChargeLimit.RelativeGluino

/-! Analytic, nonvanishing relative determinant and genuine Pfaffian on the real slice. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

open Relative (Bound)
open Propagator (green)
variable {N : ℕ+} {cut : Lattice N} {k : Fin 4} {A : Tree.Links N}
variable {u : Lattice N → ℝ} {L : Lattice N → Color} {s : ℝ}

open Chart.Coordinates (vector vector_bound total_nonneg total_norm)
variable {x : Lattice N} {P : Patch}

open Relative (core width)

variable {t : ℝ}

def family (cut : Lattice N) (A : Tree.Links N) (z : ℂ) :=
  Relative.ratio cut (wilson cut A z)

lemma initial (cut : Lattice N) (A : Tree.Links N) : family cut A 0 = 1 := by
  rw [family,wilson_zero,Relative.ratio_zero]

theorem Domain.disk (D : Domain) (cut : Lattice N) (h : length A * ‖z‖ < D.radius) :
    DifferentiableAt ℂ (family cut A) z ∧ family cut A z ≠ 0 ∧
      ‖family cut A z‖ ≤ Real.exp 1 := by
  have he := D.small cut A z h
  exact ⟨(Relative.analytic he).comp z (wilson_diff cut A z),
    Relative.nonzero he,Relative.bounded he⟩

theorem Domain.physical (D : Domain) (cut : Lattice N) (h : length A * |t| < D.radius) :
    0 < (gluinoIntegral cut (Tree.lift A t) 0 0).re ∧
    family cut A t = ((((gluinoIntegral cut (Tree.lift A t) 0 0).re /
      (gluinoIntegral cut (trivialField N) 0 0).re)^2 : ℝ) : ℂ) := by
  have hr := D.real A t h
  have he := D.small cut A t (by rwa [Complex.norm_real,Real.norm_eq_abs])
  rw [wilson_real] at he
  exact ⟨Relative.positive hr he,by rw [family,wilson_real,Relative.relative_pf cut hr]⟩

end ChargeLimit.ComplexLink
