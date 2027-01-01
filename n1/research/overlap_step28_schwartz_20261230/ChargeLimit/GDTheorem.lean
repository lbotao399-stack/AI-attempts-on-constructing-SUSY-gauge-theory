import ChargeLimit.GDWeight
import ChargeLimit.GDPeriodic

/-! One periodic finite lattice at any integer external Fourier momentum. The mixed derivative closes to the complete real vector and ghost trace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Screening (mesh mesh_pos)
open Propagator (label)
variable {N : ℕ+} {q : Lattice N} {d : ℤ}

def determinant (N : ℕ+) (i j : Fin 4) (h : ℝ) (d : ℤ) (x y : ℝ) :=
  ∑ c, sector (charge c) i momentum (translate N j d) h (wave N j d) x y

theorem finite (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    Mixed (determinant N i j h d)
      (∑ k : Lattice N, total i j 1 h (momentum k) ((d:ℝ)*mesh N)) := by
  simp only [total]
  rw [Finset.sum_comm]
  exact sum fun c => weight (charge c) i hh (fun k => wrap k j d)

def mixed (f : ℝ → ℝ → ℝ) := deriv (fun x => deriv (f x) 0) 0

theorem trace_eq (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    mixed (determinant N i j h d) =
      ∑ k : Lattice N, total i j 1 h (momentum k) ((d:ℝ)*mesh N) :=
  (finite N i j hh d).outer.deriv

end ChargeLimit.VectorLoop.FiniteDet
