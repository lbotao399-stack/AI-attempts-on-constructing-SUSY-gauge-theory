import AffineLinks.Metric

/-! Deviation of an ordered product from the affine blend of its endpoint products. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

variable (u U v V : SU2) (t r : ℝ)

theorem segment_product :
    segment u U t * segment v V t - segment (u*v) (U*V) t =
      -((t*(1-t)) • ((fundamental u-fundamental U)*(fundamental v-fundamental V))) := by
  simp only [segment,variance,fund_mul]
  abel

theorem product_cost (ht : t ∈ Icc (0:ℝ) 1)
    (p : gap u U ≤ r) (q : gap v V ≤ r) :
    ‖segment u U t * segment v V t - segment (u*v) (U*V) t‖ ≤ r^2/4 := by
  have a : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have b : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  rw [segment_product,norm_neg,norm_smul,Real.norm_of_nonneg a]
  apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) a).trans
  apply (mul_le_mul b (mul_le_mul p q (gap_nonneg v V) ((gap_nonneg u U).trans p))
    (mul_nonneg (gap_nonneg u U) (gap_nonneg v V)) (by norm_num)).trans
  exact le_of_eq (by ring)

theorem path_gap (ht : t ∈ Icc (0:ℝ) 1) (h : r ≤ 1)
    (p : gap u U ≤ r) (q : gap v V ≤ r) :
    ‖fundamental (point u U t * point v V t) - segment u U t * segment v V t‖ ≤ r^2/2 := by
  rw [fund_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (segment u U t * fundamental (point v V t)) _).trans
  rw [← sub_mul,← mul_sub]
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  rw [fund_norm_one,mul_one]
  apply (add_le_add (quadratic_cost u U t ht (p.trans h))
    (mul_le_mul (segment_bound u U t ht) (quadratic_cost v V t ht (q.trans h))
      (norm_nonneg _) zero_le_one)).trans
  nlinarith [sq_le_sq' (by linarith [gap_nonneg u U]) p,
    sq_le_sq' (by linarith [gap_nonneg v V]) q]

theorem ordered_cost (ht : t ∈ Icc (0:ℝ) 1) (h : r ≤ 1)
    (p : gap u U ≤ r) (q : gap v V ≤ r) :
    ‖fundamental (point u U t * point v V t) - segment (u*v) (U*V) t‖ ≤ 3*r^2/4 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (segment u U t * segment v V t) _).trans
  apply (add_le_add (path_gap u U v V t r ht h p q) (product_cost u U v V t r ht p q)).trans
  exact le_of_eq (by ring)

end AffineLinks

#print axioms AffineLinks.segment_product
#print axioms AffineLinks.product_cost
#print axioms AffineLinks.path_gap
#print axioms AffineLinks.ordered_cost
