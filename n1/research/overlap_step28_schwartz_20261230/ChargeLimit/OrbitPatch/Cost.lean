import ChargeLimit.OrbitPatch.Weight

/-! The new density has explicit multiplicative distortion under displacement in the maximum distance. -/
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

lemma tilt_le (hL : 0 ≤ L) (hv : dist V W ≤ r) :
    tilt L V ≤ Real.exp (L*r) * tilt L W := by
  rw [tilt,tilt,← Real.exp_add,Real.exp_le_exp]
  have he := (dist_triangle W V 1).trans (add_le_add (le_trans (dist_comm _ _).le hv) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left he hL]

lemma mass_le (hL : 0 ≤ L) (hv : dist V W ≤ r) :
    mean (tilt L) V ≤ Real.exp (L*r) * mean (tilt L) W := by
  rw [mean,mean,← integral_const_mul]
  exact integral_mono (integrable (tilt_cont L _) V)
    ((integrable (tilt_cont L _) W).const_mul _) fun g =>
      tilt_le hL ((gauge_dist g _ _).trans hv)

theorem change (hL : 0 ≤ L) (hv : dist V W ≤ r) :
    density L V ≤ Real.exp (2*L*r) * density L W := by
  rw [density,density,← mul_div_assoc,div_le_div_iff₀ (mass_pos L V) (mass_pos L W)]
  have hw : dist W V ≤ r := (dist_comm ..).le.trans hv
  refine (mul_le_mul (tilt_le hL hv) (mass_le hL hw) (mass_pos ..).le
    (mul_nonneg (Real.exp_pos _).le (tilt_pos ..).le)).trans_eq ?_
  rw [show 2*L*r = L*r+L*r by ring,Real.exp_add]
  ring

end ChargeLimit.OrbitPatch
