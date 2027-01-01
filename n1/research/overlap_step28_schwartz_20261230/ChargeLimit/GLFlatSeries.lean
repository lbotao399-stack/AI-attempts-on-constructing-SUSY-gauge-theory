import ChargeLimit.GLMass

/-! No truncation of the background dependence in the completion. The full geometric series acts on the free longitudinal line. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

lemma reg_flat (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    (regulator l i).base r h u = (fraction r h u:ℂ) • (1 : Mat Sc Sc) := by
  change (h:ℂ)^2 • ((denom r h u:ℂ)⁻¹ • (1:Mat Sc Sc)) = _
  rw [fraction,smul_smul,div_eq_mul_inv,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]

lemma series_flat (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    (series (regulator l i)).base r h u =
      (partialSum (fraction r h u):ℂ) • (1 : Mat Sc Sc) := by
  simp only [series,Jet.add,Jet.unit,cube,Jet.mul,reg_flat,smul_mul_assoc,
    smul_smul,partialSum,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_mul,add_smul,one_smul,pow_succ,pow_zero,one_mul]

lemma cube_flat (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    ((cube (regulator l i)).lift.mass).base r h u =
      ((h^2 * fraction r h u ^ 3 : ℝ):ℂ) • (1 : Mat Pol Pol) := by
  simp only [cube,Jet.lift,Jet.mass,Jet.mul,reg_flat,smul_mul_assoc,
    Matrix.smul_apply,smul_eq_mul,one_apply_eq,mul_one,smul_smul,Complex.ofReal_mul,
    pow_succ,pow_zero,one_mul]

def outer (r : ℝ) (u : Space) : Mat Pol Pol :=
  of fun a b => diff r u a * star (diff r u b)

lemma grad_outer (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    (grad l i).base r h u * ((grad l i).base r h u)ᴴ = outer r u := by
  ext a b
  exact gradient_normal _ _ _ _ _ _ _

lemma square_flat (l : ℝ) (i : Fin 4) (r h : ℝ) (u : Space) :
    (completion l i).base r h u =
      (partialSum (fraction r h u):ℂ)^2 • outer r u +
        ((h^2 * fraction r h u ^ 3 : ℝ):ℂ) • (1 : Mat Pol Pol) := by
  simp only [completion,Jet.add,Jet.mul,Jet.adj,series_flat,cube_flat,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,smul_smul,grad_outer,pow_two]

end ChargeLimit.VectorLoop
