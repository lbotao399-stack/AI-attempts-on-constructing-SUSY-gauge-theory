import ExactContacts.ChiralBounds

/-!
# An all-rank error bound independent of a complement gap
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Matrix
omit [NeZero n] in
section

variable {D : Op n}

variable (g : GW D chir) (r : Reachable D) (p q : Point n)
include g r

theorem difference_error {z : ℝ} (a : 0 ≤ z) (b : z ≤ 1) :
    chiralDifference D z p q ≤ z^4 * twoWeight D p q + z^5 * chiralDifference D 1 p q := by
  rcases chiral_monomial g r p q with h|⟨e,d,k,c,u,h⟩
  · exact (h z a).le.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (difference_bounds g r p q zero_le_one).1))
  rw [h _ a,h _ zero_le_one,e,mul_zero,zero_add,one_pow,one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one a b k) u

theorem difference_repeat (z : ℝ) (a : 0 ≤ z) (x : Point n) :
    chiralDifference D z x x = 0 := by
  by_cases h : PureKernel D
  · rw [chiralDifference_eq g r h a,r.diagonal,Complex.zero_re,mul_zero,mul_zero]
  exact chiralDifference_zero g h z _ _

theorem difference_bound_one :
    chiralDifference D 1 p q ≤ boostedVac D 1 Fin.elim0 := by
  by_cases a : PureKernel D
  · rw [chiralDifference_eq g r a zero_le_one,boosted_empty g r a zero_le_one,one_pow,one_mul,one_mul]
    have e : 0 ≤ ((zeroProjection D) (first q) (first p) * (zeroProjection D) (first p) (first q)).re := by
      have t := congrFun (congrFun (projection_star D) (first q)) (first p)
      rw [←t,Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj]
      exact Complex.normSq_nonneg _
    have f : 0 ≤ ((zeroProjection D) (first q) (second p) * (zeroProjection D) (second p) (first q)).re := by
      have t := congrFun (congrFun (projection_star D) (first q)) (second p)
      rw [←t,Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj]
      exact Complex.normSq_nonneg _
    refine mul_le_of_le_one_right (positive_complement r).le ?_
    rw [minor,Complex.sub_re,Complex.sub_re,←diagonal_real D (first p),←diagonal_real D (first q),
      ←Complex.ofReal_mul,Complex.ofReal_re]
    have u := lever_bound D (first p)
    have v := lever_bound D (first q)
    linarith only [e,f,mul_le_one₀ u.2 v.1 v.2]
  rw [chiralDifference_zero g a,boosted_zero g a]

end

end ExactContacts.Marked
