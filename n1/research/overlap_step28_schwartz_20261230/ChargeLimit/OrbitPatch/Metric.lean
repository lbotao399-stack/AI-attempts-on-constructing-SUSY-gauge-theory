import ChargeLimit.Bulk.Average

/-! Supremum distance on the links of a gauge field is preserved even by completely unrestricted gauge rotations. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}

lemma id_dist (a : SU2) : dist a 1 = chord a := by
  change dist a.val (1:Tree.Mat) = _
  rw [dist_eq_norm]
  rfl

lemma left (a b u : SU2) : dist (a*b) (a*u) ≤ dist b u := by
  change dist (a.val*b.val) (a.val*u.val) ≤ dist b.val u.val
  rw [dist_eq_norm,dist_eq_norm,← Matrix.mul_sub]
  exact (norm_mul_le _ _).trans_eq (by rw [Force.norm_group,one_mul])

lemma right (a b u : SU2) : dist (a*u) (b*u) ≤ dist a b := by
  change dist (a.val*u.val) (b.val*u.val) ≤ dist a.val b.val
  rw [dist_eq_norm,dist_eq_norm,← Matrix.sub_mul]
  exact (norm_mul_le _ _).trans_eq (by rw [Force.norm_group,mul_one])

lemma pair (a b u v : SU2) : dist (a*b) (u*v) ≤ dist a u + dist b v :=
  (dist_triangle _ (u*b) _).trans (add_le_add (right ..) (left ..))

lemma inv (a b : SU2) : dist a⁻¹ b⁻¹ ≤ dist a b := by
  have h := left a⁻¹ (b*b⁻¹) (a*b⁻¹)
  rw [mul_inv_cancel,mul_one,inv_mul_cancel_left] at h
  have ht := right b a b⁻¹
  rw [mul_inv_cancel] at ht
  exact h.trans (ht.trans_eq (dist_comm b a))

lemma gauge_dist (g : Links (Lattice N)) (V W : GaugeField N) :
    dist (gaugeTransform g V) (gaugeTransform g W) ≤ dist V W := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun e => ?_
  exact (right ..).trans ((left ..).trans (dist_le_pi_dist V W e))

end ChargeLimit.OrbitPatch
