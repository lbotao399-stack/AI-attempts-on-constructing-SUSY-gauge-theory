import ChargeLimit.GXOperators
import ChargeLimit.GXReturn

/-! Exact momentum matrices of the massive covariant ghost and the completed Wilson Hessian. Their derivatives realize the computed jets. -/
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

def ghostMatrix (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) : Fields N Sc Sc :=
  ghostOp (gradient N c i j d) (reverse N c i j d) h

def vectorMatrix (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) : Fields N Pol Pol :=
  fun x y => facesOp N c i j d x y +
    completionOp (gradient N c i j d) (reverse N c i j d) (ghostMatrix N c i j h d) h x y

theorem ghost_ok (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) :
    Realizes (ghostMatrix N c i j h d) (ghost (charge c) i)
      momentum (translate N j d) h (wave N j d) :=
  ghost_op (gradient_ok ..) (reverse_ok ..) (routing N j d)

theorem vector_ok (N : ℕ+) (c : Root) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    Realizes (vectorMatrix N c i j h d) (vector (charge c) i)
      momentum (translate N j d) h (wave N j d) :=
  (faces_ok ..).add (completion_op (gradient_ok ..) (reverse_ok ..)
    (ghost_ok ..) (routing N j d) hh)

lemma vector_price (N : ℕ+) (c : Root) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    Mixed (priceOf (vectorMatrix N c i j h d))
      (∑ k : Lattice N, (price (vector (charge c) i) vectorInv 1 h (momentum k) (wave N j d)).re) := by
  refine replacement (F:=vectorInv) (vector_ok N c i j hh d) (routing N j d) (period_vector ..) ?_
    (fun k => (propagators h (wrap k j d)).1)
  intro u
  rw [vector_flat]
  exact vector_inverse (Or.inl hh)

lemma ghost_price (N : ℕ+) (c : Root) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    Mixed (priceOf (ghostMatrix N c i j h d))
      (∑ k : Lattice N, (price (ghost (charge c) i) scalarInv 1 h (momentum k) (wave N j d)).re) :=
  replacement (F:=scalarInv) (ghost_ok N c i j h d) (routing N j d) (period_ghost ..)
    (fun _ => scalar_inverse _ _ (Or.inl hh)) (fun k => (propagators h (wrap k j d)).2)

end ChargeLimit.VectorLoop.FiniteDet
