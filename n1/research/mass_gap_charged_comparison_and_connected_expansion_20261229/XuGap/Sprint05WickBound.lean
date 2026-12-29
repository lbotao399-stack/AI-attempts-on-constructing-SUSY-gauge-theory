import XuGap.Sprint05PrimitiveGram
import XuGap.Sprint05SlotParity

/-! Entrywise statement for the residual Wick matrix with arbitrary site repetitions. -/
open Finset Equiv
open scoped ComplexInnerProductSpace Classical

namespace XuGap.Sprint05

variable {V W K A J : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
  [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {m : ℕ}

/-- For a full sparse extraction, no determinant hypothesis on the remaining
matrix is needed. The norm input is one Euclidean column bound on the underlying
covariance. Row bounds enter separately in the squared tree estimate. -/
theorem primitive_wick_bound {u v : W → V} {F : Finset W} (a b : V)
    (x y : Fin m → V) (h : Sparse u v F) (he : F.card + 2 = 2 * Fintype.card V)
    (hd : ∀ z, ∃ d, incidences u v F a b x y {z} = 2*d)
    (S : Finset K) (labels : K → V → A) (t : K → ℝ)
    (ht : ∀ k ∈ S, 0 ≤ t k ∧ t k ≤ 1)
    (row col : Fin m → J) (C : Matrix J J ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hc : ∀ j, (∑ i, ‖C i j‖^2) ≤ L^2) :
    ‖∑ σ : Perm (Fin m), if Pass u v F a b x y σ then
       ((Perm.sign σ : ℤ) : ℂ) * ∏ j, C (row (σ j)) (col j) *
         ∏ k ∈ S, if labels k (x (σ j)) = labels k (y j) then 1 else (t k : ℂ)
       else 0‖ ≤ 2 ^ (Fintype.card V - 1) * L ^ m := by
  let p := fun i => EuclideanSpace.single (row i) (1 : ℂ)
  let q : Fin m → EuclideanSpace ℂ J :=
    fun j => (WithLp.equiv _ _).symm (fun i => C i (col j))
  have hq (j : Fin m) : ‖q j‖ ≤ L := by
    have hs : ‖q j‖ ^ 2 ≤ L ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact hc (col j)
    nlinarith [norm_nonneg (q j)]
  have hprod : (∏ j, ‖q j‖) ≤ L ^ m := by
    have hl := prod_le_prod (s := univ) (fun j _ => norm_nonneg (q j)) (fun j _ => hq j)
    simpa using hl
  have hh := primitive_gram_bound a b x y h he (slot_parity u v F a b x y hd)
    S (fun k i => labels k (x i)) (fun k j => labels k (y j)) t ht p q
  have hp : (∏ i, ‖p i‖) = 1 := by simp [p]
  rw [hp, one_mul] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (by positivity :
    0 ≤ (2:ℝ) ^ (Fintype.card V - 1)))
  simpa only [damped, Matrix.of_apply, p, q, EuclideanSpace.inner_single_left,
    map_one, one_mul, WithLp.equiv_symm_pi_apply] using hh

end XuGap.Sprint05

#print axioms XuGap.Sprint05.primitive_wick_bound
