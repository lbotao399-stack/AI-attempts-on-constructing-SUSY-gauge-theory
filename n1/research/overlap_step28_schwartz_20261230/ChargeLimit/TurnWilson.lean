import ChargeLimit.TurnHopping
import ChargeLimit.RelativeRatio

/-! Algebraic Wilson continuation with the physical real slice. -/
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

def spin (k : Fin 4) (F B : FieldOp N) :=
  -((1/2:ℝ) • (F+B)) + onSpin (gamma k) * ((1/2:ℝ) • (F-B))

def wilson (cut : Lattice N) (A : Tree.Links N) (z : ℂ) :=
  core cut + onSpin gammaFive *
    ∑ k, spin k (forward cut k A z) (backward cut k A z)

lemma spin_change (k : Fin 4) (F B : FieldOp N) :
    (1 - (1/2:ℝ) • (B + star B) + onSpin (gamma k) * ((1/2:ℝ) • (B - star B))) +
      spin k (F-B) (star F - star B) =
    1 - (1/2:ℝ) • (F + star F) + onSpin (gamma k) * ((1/2:ℝ) • (F - star F)) := by
  rw [spin]
  simp only [smul_sub,smul_add,Matrix.mul_sub]
  abel

theorem wilson_real (cut : Lattice N) (A : Tree.Links N) (t : ℝ) :
    wilson cut A t = hermitianWilson cut (Tree.lift A t) := by
  rw [wilson,core,hermitianWilson,hermitianWilson,Paper.wilson,Paper.wilson,← Matrix.mul_add,
    add_assoc,← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by rw [forward_real,backward_real,spin_change]

lemma wilson_zero (cut : Lattice N) (A : Tree.Links N) :
    wilson cut A 0 = core cut := by
  rw [← Complex.ofReal_zero,wilson_real,(Tree.lifted A).cold]
  rfl

end ChargeLimit.ComplexLink
