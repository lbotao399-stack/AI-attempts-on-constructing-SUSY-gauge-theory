import ExactContacts.TraceTail

/-!
# Bounds in both directions without control of the total mass
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (b : Geometry) (β : ℝ) {r : ℝ}

theorem spread_zero {U : Config b.n} (h : twistedGauge β U = 0) (r : ℝ) :
    spreadDensity β r U = 0 := by rw [spread_formula b,h,zero_mul]

theorem spread_nonneg (r : ℝ) (U : Config b.n) :
    0 ≤ spreadDensity β r U := by
  rw [spread_formula b]
  exact mul_nonneg (gauge_positive _ _) (least_nonneg (XuGap.MagneticGrid.site_nonnegative U) _ _)

theorem tail_upper (p : 0 < r) (U : Config b.n) :
    tailDensity β r U ≤ 2 * spreadDensity β (r/4) U := by
  by_cases h : twistedGauge β U = 0
  · simp [tailDensity,edgeDensity,← gauge_eq,h,spread_zero b β h]
  rw [spread_formula b,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pair_from_end (actual_site_sign h) radius (r/4)) (gauge_positive _ _))
  simp only [tailDensity,outsidePair,farEnd,radius_dist,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases a : r ≤ radius x y
  · have z : x ≠ y := fun e => (not_le.mpr p) (by simpa [e,radius_zero] using a)
    rw [if_pos a,if_pos (by linarith : 2*(r/4) < radius x y),one_mul,edge_native b β x y z]
  rw [if_neg a]
  refine mul_nonneg (gauge_positive _ _) (mul_nonneg ?_ (XuGap.MagneticGrid.site_nonnegative _ _ _))
  split <;> norm_num

theorem spread_upper (p : 0 < r) (U : Config b.n) :
    2 * spreadDensity β (2*r) U ≤ 5 * tailDensity β r U := by
  by_cases h : twistedGauge β U = 0
  · simp [tailDensity,edgeDensity,← gauge_eq,h,spread_zero b β h]
  rw [spread_formula b,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (end_from_pair (actual_site_sign h) radius p.le)
    (gauge_positive _ _)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 5)
  simp only [tailDensity,outsidePair,farEnd,radius_dist,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases a : r < radius x y
  · have z : x ≠ y := fun e => (not_le.mpr p) (by simpa [e,radius_zero] using a.le)
    rw [if_pos a,if_pos a.le,one_mul,edge_native b β x y z]
  rw [if_neg a,zero_mul,mul_zero]
  split
  · exact (Complex.nonneg_iff.mp (edge_density_nonneg b β _ _ U)).1
  exact le_rfl

theorem tail_le (p : 0 < r) :
    undividedTail (n:=b.n) β r ≤ 2 * spread b.n β (r/4) := by
  rw [← tail_value b,spread,← integral_const_mul]
  exact integral_mono (tail_integrable b _ _) ((spread_integrable b _ _).const_mul _)
    (tail_upper b β p)

theorem spread_le (p : 0 < r) :
    2 * spread b.n β (2*r) ≤ 5 * undividedTail (n:=b.n) β r := by
  rw [← tail_value b,spread,← integral_const_mul,← integral_const_mul]
  exact integral_mono ((spread_integrable b _ _).const_mul _) ((tail_integrable b _ _).const_mul _)
    (spread_upper b β p)

end ExactContacts.Marked
