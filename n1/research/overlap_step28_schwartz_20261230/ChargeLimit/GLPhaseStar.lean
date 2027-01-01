import ChargeLimit.GLFace

/-! Opposite-frequency transport equals complex conjugation, including the last inverse edge. -/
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

lemma z_flip (r : ℝ) (w : Space) (m : Fin 4) :
    star (z r (-w) m) = z r w m := by
  change star (Complex.exp (↑(r * (-w) m) * I)) = Complex.exp (↑(r * w m) * I)
  rw [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  simp

lemma transported_flip (i : Fin 4) (r : ℝ) (w : Space) (m n p : Fin 4) :
    star (transport i r (-w) m n p) = transport i r w m n p := by
  fin_cases p <;> simp [transport,star_mul',z_flip]

lemma rotated_flip (l : ℝ) (i : Fin 4) (r : ℝ) (v w : Space) (a m n : Fin 4) :
    star (rotated l i r v (-w) a m n) =
      -(l:ℂ) * I * ∑ p, star (leg r v a m n p) * transport i r w m n p := by
  simp only [rotated,star_mul',star_sum,transported_flip]
  rw [show star (l:ℂ) = l from Complex.conj_ofReal l,show star I = -I from Complex.conj_I]
  ring

end ChargeLimit.VectorLoop
