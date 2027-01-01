import ChargeLimit.SignedPlane

/-! Projected response on an explicit signed two-letter measurement for every antiperiodic momentum. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open Dispersion (phase angle antiperiodic record)
open Cube (proj)

def measured (hc : IsCutoff c) (P : ℝ → GaugeField N)
    (l : Fin 4 → ℤ) (d : Bool) (v w : ℂ) (x : Lattice N) (a : Fin 3) (s b : Fin 4)
    (β t : ℝ) :=
  let u := Dispersion.test (phase (angle N l)) x a b
  (proj d s s) * ratio β hc (Tree.response β hc v w x s) (external u (P t)) (P t) *
    (proj (!d) b b)

theorem projected (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A)
    (l : Fin 4 → ℤ) (d : Bool) {t : ℂ} (ht : t ≠ 0) (v w : ℂ)
    (x : Lattice N) (a : Fin 3) (s b : Fin 4) :
    CResponds (measured hc P l d v w x a s b)
      (Projection.output (phase (angle N l)) d t v w A x a s b) := by
  rw [← Projection.project (antiperiodic N l) d ht v w A x a]
  unfold measured
  simp only [proj,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,
    record,Matrix.of_apply]
  exact ((amputated hc hP k (Dispersion.test (phase (angle N l)) x a b) v w x s).const_mul (Cube.mask d s)).mul_const
    (Cube.mask (!d) b)

end Signed

end ChargeLimit.Thermal
