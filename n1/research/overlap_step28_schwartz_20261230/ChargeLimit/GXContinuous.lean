import ChargeLimit.GXOperators

/-! Joint continuity of the spatially summed background matrices before inversion. -/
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

abbrev Plane := ℝ × ℝ

lemma grad_cont (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) :
    Continuous (fun z : Plane => gradient N c i j d z.1 z.2) := by
  apply continuous_matrix
  intro a b
  simp only [gradient,op,Matrix.of_apply,extract,gradPiece,neighbor]
  fun_prop

lemma rev_cont (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) :
    Continuous (fun z : Plane => reverse N c i j d z.1 z.2) :=
  ((grad_cont N c i j d).comp continuous_swap).matrix_conjTranspose

lemma face_cont (N : ℕ+) (c : Root) (i j : Fin 4) (d : ℤ) :
    Continuous (fun z : Plane => facesOp N c i j d z.1 z.2) := by
  apply continuous_matrix
  intro a b
  simp only [facesOp,op,Matrix.of_apply,extract,wilsonPiece,entry_eq,entry,faces,kernel,
    multiplier,VectorLoop.wave,factor]
  fun_prop

lemma copies_cont (M : Type) [Fintype M] [DecidableEq M] :
    Continuous (copies (M:=M)) := by
  apply continuous_matrix
  intro a b
  simp only [copies,Matrix.of_apply]
  split <;> fun_prop

end ChargeLimit.VectorLoop.FiniteDet
