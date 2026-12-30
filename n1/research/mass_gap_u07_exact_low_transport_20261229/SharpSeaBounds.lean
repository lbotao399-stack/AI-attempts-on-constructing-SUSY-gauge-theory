import XuGap.SharpSeaRow
import XuGap.SharpLowCap

/-!
# Counting cap for a measured row

The price L may be chosen arbitrarily close to one as the loss angle
goes to zero. For squared loss at most one half take L equal to √2.
-/

noncomputable section
open LinearMap XuGap.Measured.Sea
namespace XuGap.SharpLow

variable {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    {c L : ℝ} (hc : 0 < c) (hc' : c < 1) (hl : 0 ≤ L)
    (hk : 1 ≤ (1-c^2)*L^2)

include hc hc' hl hk in
theorem root_bound (x : E) (y : E') (hy : (1-c^2)*‖y‖^2 ≤ ‖x‖^2) :
    ‖y‖ ≤ L*‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hl (norm_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < 1-c^2 by nlinarith)
  rw [mul_pow,← mul_assoc]
  exact hy.trans (le_mul_of_one_le_left (sq_nonneg _) hk)

theorem two_cap (hc : c^2 ≤ 1/2) : 1 ≤ (1-c^2)*(Real.sqrt 2)^2 := by
  rw [Real.sq_sqrt (by norm_num)]
  linarith only [hc]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

include hc hc' hl hk in
theorem bounded_row (T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J)
    (h : ∀ x, (1-c^2)*‖T x‖^2 ≤ ‖x‖^2) (u : J → ℂ) :
    len (pull T u) ≤ L * len u :=
  pull_bound T u hl fun x => root_bound hc hc' hl hk x _ (h x)

omit [DecidableEq I] in
include hl in
theorem pair_bound {u v f g : I → ℂ} (hf : len f ≤ L * len u) (hg : len g ≤ L * len v) :
    len u * len v + len f * len g ≤ (1 + L^2) * (len u * len v) := by
  have h := mul_le_mul hf hg (len_nonneg _) (mul_nonneg hl (len_nonneg _))
  linarith only [h]

#print axioms XuGap.SharpLow.root_bound
#print axioms XuGap.SharpLow.two_cap
#print axioms XuGap.SharpLow.bounded_row
#print axioms XuGap.SharpLow.pair_bound

end XuGap.SharpLow
