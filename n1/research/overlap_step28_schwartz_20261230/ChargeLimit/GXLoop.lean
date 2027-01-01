import ChargeLimit.GXComplete

/-! The mixed log determinant of the full background-dependent charged matrices is the real vector and ghost loop at every integer external wave. -/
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
variable {c : Root}

def fullSector (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) (x y : ℝ) :=
  priceOf (vectorMatrix N c i j h d) x y / 2 - priceOf (ghostMatrix N c i j h d) x y

def full (N : ℕ+) (i j : Fin 4) (h : ℝ) (d : ℤ) (x y : ℝ) :=
  ∑ c, fullSector N c i j h d x y

theorem full_charge (N : ℕ+) (c : Root) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    Mixed (fullSector N c i j h d)
      (∑ k : Lattice N, charged (charge c) i 1 h (momentum k) (wave N j d)) := by
  simp only [charged,Complex.sub_re,half_re,Finset.sum_sub_distrib,← Finset.sum_div]
  exact (vector_price N c i j hh d).half.sub (ghost_price N c i j hh d)

theorem full_loop (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    Mixed (full N i j h d)
      (∑ k : Lattice N, total i j 1 h (momentum k) ((d:ℝ)*mesh N)) := by
  simp only [total]
  rw [Finset.sum_comm]
  exact sum fun c => full_charge N c i j hh d

theorem same (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    mixed (full N i j h d) = mixed (determinant N i j h d) :=
  (full_loop N i j hh d).outer.deriv.trans (trace_eq N i j hh d).symm

end ChargeLimit.VectorLoop.FiniteDet
