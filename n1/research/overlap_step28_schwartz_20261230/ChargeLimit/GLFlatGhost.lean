import ChargeLimit.GLGradient
import ChargeLimit.GLLap

/-! Exact scalar and gradient blocks at the flat vacuum. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

lemma grad_norm (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    ((grad l i).base r h u)ᴴ * (grad l i).base r h u = (lap r u:ℂ) • (1 : Mat Sc Sc) := by
  ext a b
  cases a
  cases b
  simp only [Matrix.mul_apply,conjTranspose_apply,grad,of_apply,star_neg,neg_mul_neg,
    Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one,diff_sum]

lemma ghost_flat (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    (ghost l i).base r h u = (denom r h u:ℂ) • (1 : Mat Sc Sc) := by
  simp only [ghost,Jet.add,Jet.mul,Jet.adj,Jet.mass,Jet.unit,grad_norm,denom,Complex.ofReal_add,
    Complex.ofReal_pow,add_smul]

lemma gradient_normal (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) (a b : Fin 4) :
    ((grad l i).base r h u * ((grad l i).base r h u)ᴴ) a b =
      diff r u a * star (diff r u b) := by
  simp [Matrix.mul_apply,grad,Sc]

end ChargeLimit.VectorLoop
