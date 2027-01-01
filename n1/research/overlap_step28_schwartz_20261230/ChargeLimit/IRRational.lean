import ChargeLimit.IRBubble

/-! The exact zero-radius kernel on a line and the quadratic coefficient of an affine fraction. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis)
open Screening (Jet quad jet)

def slope (i j : Fin 4) (u : Space) :=
  2 * u i * (axis j i) - u j

def input (u : Space) (j : Fin 4) (t : ℝ) := 1 + 2 * u j * t + t * t

lemma input_eq (hu : ‖u‖ = 1) (j : Fin 4) (t : ℝ) :
    ‖u + t • axis j‖^2 = input u j t := by
  rw [norm_add_sq_real,real_inner_smul_right,Annulus.axis_dot,norm_smul,Annulus.axis_norm,
    hu,Real.norm_eq_abs,mul_one,sq_abs,input]
  ring

lemma fraction (hu : ‖u‖ = 1) (i j : Fin 4) (t : ℝ) :
    homogeneous i u (u + t • axis j) =
      (-2 * (2 * u i ^ 2 - 1) + -2 * slope i j u * t) / input u j t := by
  rw [homogeneous,hu,input_eq hu,inner_add_right,real_inner_smul_right,
    Annulus.axis_dot,real_inner_self_eq_norm_sq,hu,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,slope]
  ring

lemma jet_id : Jet (fun t : ℝ => t) 0 1 0 := by
  refine ⟨contDiffAt_id,rfl,?_,?_⟩ <;> simp

lemma affine (a b : ℝ) : Jet (fun t => a + b*t) a b 0 := by
  simpa using (Jet.const a).add ((Jet.const b).mul jet_id)

lemma input_jet (u : Space) (j : Fin 4) : Jet (input u j) 1 (2 * u j) 1 := by
  unfold input
  simpa using (affine 1 (2 * u j)).add (jet_id.mul jet_id)

end ChargeLimit.Infrared
