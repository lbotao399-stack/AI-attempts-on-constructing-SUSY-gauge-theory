import ChargeLimit.GLFlatSeries

/-! A literal inverse of the regulated vector symbol from the gradient rank-one identity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

def principal (r h : ℝ) (u : Space) : Mat Pol Pol :=
  (transverse r h u:ℂ) • (1 : Mat Pol Pol) + (longitudinal r h u:ℂ) • outer r u

def vectorInv : Symbol Pol := fun r h u =>
  (transverse r h u:ℂ)⁻¹ • ((1 : Mat Pol Pol) -
    ((longitudinal r h u : ℂ) / parallelMass r h u) • outer r u)

lemma outer_sq (r : ℝ) (u : Space) : outer r u * outer r u = (lap r u:ℂ) • outer r u := by
  let X := (grad 0 0).base r 0 u
  have he : X * Xᴴ = outer r u := grad_outer _ _ _ _ _
  have hf : Xᴴ * X = (lap r u:ℂ) • (1 : Mat Sc Sc) := grad_norm _ _ _ _ _
  rw [← he,← Matrix.mul_assoc,Matrix.mul_assoc X Xᴴ X,hf,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul]

lemma principal_outer (r h : ℝ) (u : Space) :
    principal r h u * outer r u = (parallelMass r h u:ℂ) • outer r u := by
  rw [principal,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    outer_sq,smul_smul,← add_smul,parallelMass,Complex.ofReal_add,Complex.ofReal_mul]

lemma vector_inverse (hs : Safe r h u) :
    principal r h u * vectorInv r h u = 1 := by
  have ha : (transverse r h u:ℂ) ≠ 0 := by exact_mod_cast hs.transverse_pos.ne'
  have hb : (parallelMass r h u:ℂ) ≠ 0 := by exact_mod_cast hs.parallel_pos.ne'
  change principal r h u * ((transverse r h u:ℂ)⁻¹ • ((1 : Mat Pol Pol) -
    ((longitudinal r h u : ℂ) / parallelMass r h u) • outer r u)) = _
  rw [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,principal_outer,
    smul_smul,div_mul_cancel₀ _ hb,principal,add_sub_cancel_right,smul_smul,
    inv_mul_cancel₀ ha,one_smul]

end ChargeLimit.VectorLoop
