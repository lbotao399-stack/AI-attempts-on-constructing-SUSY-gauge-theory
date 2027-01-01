import ChargeLimit.GLLeading

/-! Contract the curvature with the divergence, keeping the full external direction until the cancellation. -/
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

lemma mixed_contract (u : Space) (i a b : Fin 4) :
    faces (fun m n => wedge (modes u) a m n * wedge (delta i) b m n) =
      ↑(u i) * inc a b - ↑(u b) * inc a i := by
  rw [contract]
  simp only [delta,inc_sum,modes]

lemma reverse_contract (u : Space) (i a b : Fin 4) :
    faces (fun m n => wedge (delta i) a m n * wedge (modes u) b m n) =
      ↑(u i) * inc a b - inc b i * ↑(u a) := by
  rw [show (fun m n => wedge (delta i) a m n * wedge (modes u) b m n) =
    (fun m n => wedge (modes u) b m n * wedge (delta i) a m n) by
      funext m n; rw [mul_comm],mixed_contract,inc_symm b a,mul_comm (↑(u a):ℂ)]

lemma leading_vertex (l : ℝ) (i : Fin 4) (u w : Space) (a b m n : Fin 4) :
    vertex l i 0 u w a b m n = (l:ℂ) *
      (wedge (modes (u+w)) a m n * wedge (delta i) b m n +
       wedge (delta i) a m n * wedge (modes u) b m n +
       wedge (modes w) i m n * wedge (delta a) b m n) := by
  simp only [vertex,curl_zero,rotated_zero,alternator_zero,star_mul',star_modes,star_delta,
    show star (l:ℂ) = l from Complex.conj_ofReal l,show star I = -I from Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma faces_add (A B : Tile) :
    faces (fun m n => A m n + B m n) = faces A + faces B := by
  simp only [faces,Finset.sum_add_distrib,add_div]

lemma faces_scale (x : ℂ) (A : Tile) :
    faces (fun m n => x * A m n) = x * faces A := by
  simp only [faces,← Finset.mul_sum,mul_div_assoc]

end ChargeLimit.VectorLoop
