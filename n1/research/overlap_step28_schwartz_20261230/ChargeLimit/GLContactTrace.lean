import ChargeLimit.GLContactLimit
import ChargeLimit.GLTraceSpin

/-! The full vector and ghost Hessians have the same scalar contact entry in the homogeneous limit. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)

theorem vector_both (l : ℝ) (i : Fin 4) (u w : Space) :
    (vector l i).both 0 0 u w = (2*(l:ℂ)^2) • (1 : Mat Pol Pol) := by
  ext a b
  change ((wilson l i).both 0 0 u w + (completion l i).both 0 0 u w) a b = _
  rw [Matrix.add_apply,bare_contact,completed_contact,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,inc]
  ring

theorem ghost_both (l : ℝ) (i : Fin 4) (u w : Space) :
    (ghost l i).both 0 0 u w = (2*(l:ℂ)^2) • (1 : Mat Sc Sc) := by
  simp only [ghost,Jet.add,Jet.adj,Jet.mass,Jet.unit,Jet.mul,fixed_grad,conjTranspose_zero,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,smul_zero,add_zero]
  ext a b
  cases a
  cases b
  simp [grad,Matrix.mul_apply,Infrared.z_zero,inc,Pol]
  ring_nf
  simp

lemma vector_contact_trace (hu : ‖u‖ = 1) (l : ℝ) (i : Fin 4) (w : Space) :
    contact (vector l i) vectorInv 0 0 u w = 8*(l:ℂ)^2 := by
  rw [contact,vector_both,(vacuum_inverses u).1,hu]
  norm_num [trace_smul,trace_one,Pol]
  ring

lemma ghost_contact_trace (hu : ‖u‖ = 1) (l : ℝ) (i : Fin 4) (w : Space) :
    contact (ghost l i) scalarInv 0 0 u w = 2*(l:ℂ)^2 := by
  rw [contact,ghost_both,(vacuum_inverses u).2,hu]
  norm_num [trace_smul,trace_one,Sc]

end ChargeLimit.VectorLoop
