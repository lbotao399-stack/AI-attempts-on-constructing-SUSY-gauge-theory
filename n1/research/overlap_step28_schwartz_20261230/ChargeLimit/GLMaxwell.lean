import ChargeLimit.GLPrincipal
import ChargeLimit.GLWedge

/-! The bare Wilson two-form gives the exact lattice Maxwell matrix before gauge completion. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

def curl (r : ℝ) (u : Space) (a m n : Fin 4) := wedge (diff r u) a m n

def bare (r : ℝ) (u : Space) : Mat Pol Pol :=
  of fun a b => faces (fun m n => star (curl r u a m n) * curl r u b m n)

lemma wedge_star (x : Vec) (a m n : Fin 4) :
    star (wedge x a m n) = wedge (fun k => star (x k)) a m n := by
  simp only [wedge,star_sub,star_mul',inc_conj]

lemma bare_eq (r : ℝ) (u : Space) : bare r u = maxwell r u := by
  ext a b
  simp only [bare,Matrix.of_apply,curl,wedge_star,contract,diff_sum,maxwell,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,outer,inc]
  ring

end ChargeLimit.VectorLoop
