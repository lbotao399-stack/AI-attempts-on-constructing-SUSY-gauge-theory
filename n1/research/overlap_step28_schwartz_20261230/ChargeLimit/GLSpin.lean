import ChargeLimit.GLContract
import ChargeLimit.GLMinimal

/-! The longitudinal term cancels exactly and leaves the coefficient two of the curvature coupling. -/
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

theorem vector_hop (l : ℝ) (i : Fin 4) (u w : Space) (a b : Fin 4) :
    (vector l i).hop 0 0 u w a b =
      (l:ℂ) * ((2 * ↑(u i) + ↑(w i)) * inc a b +
        2 * ↑(w a) * inc b i - 2 * ↑(w b) * inc a i) := by
  have hv := funext fun m => funext fun n => leading_vertex l i u w a b m n
  simp only [vector,Jet.add,Matrix.add_apply,wilson,of_apply,longitudinal_hop,hv,
    faces_scale,faces_add,mixed_contract,reverse_contract,PiLp.add_apply,Complex.ofReal_add]
  rw [inc_symm i b,inc_symm i a]
  ring

lemma seagull_zero (l : ℝ) (i : Fin 4) (u w : Space) (a b m n : Fin 4) :
    seagull l i 0 u w a b m n = seagull l i 0 u 0 a b m n := by
  simp only [seagull,legMixed,turn,phase,transport_base]

lemma ghost_contact (l : ℝ) (i : Fin 4) (u w : Space) :
    (ghost l i).both 0 0 u w = (ghost l i).both 0 0 u 0 := by
  have he (U V : Space) : (grad l i).hop 0 0 U V = (grad l i).hop 0 0 u 0 := by
    simp only [grad,Infrared.z_zero]
  have hb (U V : Space) : (grad l i).both 0 0 U V = 0 := by
    ext a b
    simp [grad]
  simp only [ghost,Jet.add,Jet.mul,Jet.adj,he,hb,Jet.mass,Jet.unit]

lemma vector_contact (l : ℝ) (i : Fin 4) (u w : Space) :
    (vector l i).both 0 0 u w = (vector l i).both 0 0 u 0 := by
  have he (U V : Space) : (grad l i).hop 0 0 U V = (grad l i).hop 0 0 u 0 := by
    simp only [grad,Infrared.z_zero]
  have hb (U V : Space) : (grad l i).both 0 0 U V = 0 := by
    ext a b
    simp [grad]
  have hw : (wilson l i).both 0 0 u w = (wilson l i).both 0 0 u 0 := by
    ext a b
    simp only [wilson,of_apply,faces,seagull_zero]
  simp only [vector,Jet.add,off_both,hw,Jet.mul,Jet.adj,he,hb]

end ChargeLimit.VectorLoop
