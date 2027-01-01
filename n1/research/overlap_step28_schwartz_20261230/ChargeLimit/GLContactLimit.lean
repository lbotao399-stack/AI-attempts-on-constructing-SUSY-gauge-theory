import ChargeLimit.GLSpin

/-! The full two-leg Wilson contact contracts to twice the transverse projection away from the insertion axis. -/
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

lemma local_contact (l : ℝ) (i : Fin 4) (u w : Space) (a b m n : Fin 4) :
    seagull l i 0 u w a b m n =
      2 * (l:ℂ)^2 * (wedge (delta i) a m n * wedge (delta i) b m n) := by
  have hc (p q : Fin 4) : (starRingEnd ℂ) (inc p q) = inc p q := inc_conj p q
  simp [hc,seagull,legMixed,turn,phase,transport_base,leg_base,Fin.sum_univ_four,delta,wedge]
  ring

lemma bare_contact (l : ℝ) (i : Fin 4) (u w : Space) (a b : Fin 4) :
    (wilson l i).both 0 0 u w a b =
      2 * (l:ℂ)^2 * (inc a b - inc a i * inc b i) := by
  have hv := funext fun m => funext fun n => local_contact l i u w a b m n
  simp only [wilson,of_apply,hv,faces_scale,contract,delta,inc_sum,inc_eq]
  ring

lemma fixed_grad (l : ℝ) (i : Fin 4) (u w : Space) :
    (grad l i).both 0 0 u w = 0 := by
  ext a b
  simp [grad]

lemma completed_contact (l : ℝ) (i : Fin 4) (u w : Space) (a b : Fin 4) :
    (completion l i).both 0 0 u w a b = 2 * (l:ℂ)^2 * inc a i * inc b i := by
  rw [off_both]
  simp only [Jet.mul,Jet.adj,fixed_grad,conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul,zero_add]
  simp only [grad,Matrix.add_apply,Matrix.mul_apply,of_apply,conjTranspose_apply,Infrared.z_zero,
    Pi.one_apply,mul_one,star_mul',star_neg,scalar_star,i_star,inc_conj,Sc,Fintype.sum_unique]
  ring_nf
  rw [Complex.I_sq]
  ring

end ChargeLimit.VectorLoop
