import ChargeLimit.GLTransverse
import ChargeLimit.GLPrice
import ChargeLimit.IRRational

/-! The transverse vector and ghost products at zero radius. The two inverse momenta are kept separate. -/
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

lemma orbital_trace (e : i ≠ j) (u : Space) (s : ℝ) :
    trace (orbital i j u (-s) * orbital i j u s) = (4:ℂ)*↑(u i)^2 + 2*(s:ℂ)^2 := by
  rw [orbital,orbital]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,mul_one,
    trace_add,trace_smul,trace_one,plane_square e,plane_trace e,smul_eq_mul,
    Fintype.card_fin,Complex.ofReal_neg,Pol]
  norm_num
  ring

lemma ghost_product (e : i ≠ j) (hu : ‖u‖ = 1) (l s : ℝ) :
    bubble (ghost l i) scalarInv 0 0 u (s • axis j) =
      4 * (l:ℂ)^2 * ↑(u i)^2 / ↑(Infrared.input u j s) := by
  rw [bubble,(vacuum_inverses u).2,(vacuum_inverses (u+s • axis j)).2,
    scalar_back e,scalar_transverse e,hu,Infrared.input_eq hu]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,trace_smul,trace_one,smul_eq_mul,
    Sc,Fintype.card_unit,Complex.ofReal_pow,Complex.ofReal_one,div_eq_mul_inv]
  norm_num
  ring

lemma vector_product (e : i ≠ j) (hu : ‖u‖ = 1) (l s : ℝ) :
    bubble (vector l i) vectorInv 0 0 u (s • axis j) =
      4 * (l:ℂ)^2 * (4 * ↑(u i)^2 + 2 * (s:ℂ)^2) / ↑(Infrared.input u j s) := by
  rw [bubble,(vacuum_inverses u).1,(vacuum_inverses (u+s • axis j)).1,
    back_transverse e,vector_transverse e,hu,Infrared.input_eq hu]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,trace_smul,smul_eq_mul,
    Complex.ofReal_pow,Complex.ofReal_one,div_eq_mul_inv,orbital_trace e]
  norm_num
  ring

end ChargeLimit.VectorLoop
