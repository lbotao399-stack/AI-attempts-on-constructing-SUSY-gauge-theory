import ChargeLimit.GLProductRule
import ChargeLimit.GLMixed

/-! Exact cancellation of the apparent 1/r singularity in the plaquette vertex. -/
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

lemma factorization (l : ℝ) (i : Fin 4) (r : ℝ) (u w : Space) (a b m n : Fin 4) :
    (∑ p, ∑ q, star (leg r (u+w) a m n p) * leg r u b m n q *
      legLinear l i r w m n p q) = (r:ℂ) * vertex l i r u w a b m n := by
  unfold legLinear turn
  rw [distribute (fun p => star (leg r (u+w) a m n p)) (leg r u b m n)
    (transport i r w m n) ((l:ℂ)*I) (phase i r w m n)]
  rw [vertex,rotated_flip,← star_sum,leg_sum,leg_sum,star_mul',
    show star (r:ℂ) = r from Complex.conj_ofReal r,phase,transport_end]
  unfold alternator rotated curl
  ring

def kernel (l : ℝ) (i : Fin 4) (r : ℝ) (v u w : Space) (a b m n : Fin 4)
    (x y : ℂ) :=
  ∑ p, ∑ q, star (leg r v a m n p) * leg r u b m n q * multiplier l i r w m n p q x y

lemma kernel_free (l : ℝ) (i : Fin 4) (r : ℝ) (u w : Space) (a b m n : Fin 4) :
    kernel l i r u u w a b m n 0 0 =
      (r:ℂ)^2 * (star (curl r u a m n) * curl r u b m n) := by
  simp only [kernel,multiplier,wave,factor,zero_mul,zero_add,mul_zero,Complex.exp_zero,
    Complex.cos_zero,Complex.sin_zero,sub_zero,mul_one,← Finset.mul_sum,
    ← Finset.sum_mul,← star_sum,leg_sum,star_mul']
  rw [show star (r:ℂ) = r from Complex.conj_ofReal r,curl,curl]
  ring

theorem kernel_first (l : ℝ) (i : Fin 4) (r : ℝ) (u w : Space) (a b m n : Fin 4) :
    HasDerivAt (fun x => kernel l i r (u+w) u w a b m n x 0)
      ((r:ℂ) * vertex l i r u w a b m n) 0 := by
  rw [← factorization]
  unfold kernel
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
    (multiplier_first l i r w m n p q).const_mul _

end ChargeLimit.VectorLoop
