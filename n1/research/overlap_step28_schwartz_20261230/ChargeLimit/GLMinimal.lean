import ChargeLimit.GLInserts

/-! The two charged gradients give the longitudinal and ghost single insertions independently of the Wilson face. -/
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

lemma scalar_star (t : ℝ) : star (t:ℂ) = t := Complex.conj_ofReal t
lemma i_star : star I = -I := Complex.conj_I

lemma longitudinal_hop (l : ℝ) (i : Fin 4) (u w : Space) (a b : Fin 4) :
    (completion l i).hop 0 0 u w a b = (l:ℂ) *
      (↑((u+w) a) * inc b i + inc a i * ↑(u b)) := by
  rw [off_hop]
  simp only [Jet.mul,Jet.adj,grad,of_apply,Matrix.add_apply,Matrix.mul_apply,
    conjTranspose_apply,diff_zero,Infrared.z_zero,Pi.one_apply,mul_one,star_neg,star_mul',inc_conj,
    scalar_star,i_star,Sc,Fintype.sum_unique]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma scalar_hop (l : ℝ) (i : Fin 4) (u w : Space) :
    (ghost l i).hop 0 0 u w () () = (l:ℂ) * (2 * ↑(u i) + ↑(w i)) := by
  simp only [ghost,Jet.add,Jet.mul,Jet.adj,Jet.mass,Jet.unit,grad,Matrix.add_apply,
    Matrix.mul_apply,of_apply,conjTranspose_apply,diff_zero,Infrared.z_zero,Pi.one_apply,mul_one,
    star_neg,star_mul',inc_conj,scalar_star,i_star,smul_zero,add_zero]
  have hp (a : Pol) : star (-(↑((u+w) a)*I)) * (-(l:ℂ)*I*inc a i) =
      (l:ℂ)*↑((u+w) a)*inc a i := by
    simp only [star_neg,star_mul',scalar_star,i_star]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hm (a : Pol) : star (-(l:ℂ)*I*inc a i) * (-(↑(u a)*I)) =
      (l:ℂ)*↑(u a)*inc a i := by
    simp only [star_neg,star_mul',scalar_star,i_star,inc_conj]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [star_neg,star_mul',scalar_star,i_star,inc_conj] at hp hm
  simp only [hp,hm,inc_sum]
  rw [PiLp.add_apply,Complex.ofReal_add]
  ring

end ChargeLimit.VectorLoop
