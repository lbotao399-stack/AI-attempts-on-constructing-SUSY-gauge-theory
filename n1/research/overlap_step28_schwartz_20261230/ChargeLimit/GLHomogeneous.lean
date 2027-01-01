import ChargeLimit.GLContactTrace
import ChargeLimit.GLResidue

/-! The exact rational function in a transverse wave after both spin traces, the contact and all three adjoint colors. -/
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

lemma charged_limit (e : i ≠ j) (hu : ‖u‖ = 1) (l s : ℝ) :
    charged l i 0 0 u (s • axis j) =
      2 * l^2 - 4 * l^2 * (u i^2 + s^2) / Infrared.input u j s := by
  unfold charged price
  rw [vector_contact_trace hu,ghost_contact_trace hu,vector_product e hu,ghost_product e hu]
  conv_rhs => rw [← Complex.ofReal_re (2 * l^2 - _)]
  congr 1
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem total_limit (e : i ≠ j) (hu : ‖u‖ = 1) (s : ℝ) :
    total i j 0 0 u s = 16 - 32 * (u i^2 + s^2) / Infrared.input u j s := by
  simp only [total,Root,Fin.sum_univ_three,charged_limit e hu,div_eq_mul_inv]
  rw [show charge 0 = 2 from rfl,show charge 1 = -2 from rfl,show charge 2 = 0 from rfl]
  ring

lemma total_smooth (i j : Fin 4) (hs : Safe r h u) :
    ContDiffAt ℝ 2 (total i j r h u) 0 := by
  have ht : ContDiffAt ℝ 2 (model i j) ((r,h,u),0) := (model_smooth i j hs).of_le
    (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))
  exact ht.comp (f:=fun t : ℝ => ((r,h,u),t)) 0 (by fun_prop)

end ChargeLimit.VectorLoop
