import ChargeLimit.GLFold
import ChargeLimit.GLFactorization
import ChargeLimit.GLContact

/-! The full charged face kernel gives the flat, single-transfer and double-transfer entries at the specified momenta. -/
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
variable {α δ x y X Y J K : ℂ}

theorem kernel_both (l : ℝ) (i : Fin 4) (r : ℝ) (u w : Space) (a b m n : Fin 4) :
    Cross (kernel l i r u u w a b m n) (seagull l i r u w a b m n) := by
  unfold kernel seagull
  exact Cross.sum fun p => Cross.sum fun q =>
    (multiplier_cross l i r w m n p q).scale _

def entry (l : ℝ) (i : Fin 4) (r : ℝ) (v u w : Space) (a b : Fin 4) (x y : ℂ) :=
  faces fun m n => kernel l i r v u w a b m n x y

theorem entry_first (l : ℝ) (i : Fin 4) (r h : ℝ) (u w : Space) (a b : Fin 4) :
    HasDerivAt (fun x => entry l i r (u+w) u w a b x 0)
      ((r:ℂ) * (wilson l i).hop r h u w a b) 0 := by
  simp only [wilson,of_apply,entry,faces,← mul_div_assoc,Finset.mul_sum]
  exact (HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ =>
    kernel_first l i r u w a b m n).div_const 2

theorem entry_both (l : ℝ) (i : Fin 4) (r h : ℝ) (u w : Space) (a b : Fin 4) :
    HasDerivAt (fun y => deriv (fun x => entry l i r u u w a b x y) 0)
      ((wilson l i).both r h u w a b) 0 := by
  have ht := (Cross.sum fun m => Cross.sum fun n =>
    kernel_both l i r u w a b m n).scale (2:ℂ)⁻¹
  simpa only [entry,faces,wilson,of_apply,div_eq_inv_mul] using ht.2

end ChargeLimit.VectorLoop
