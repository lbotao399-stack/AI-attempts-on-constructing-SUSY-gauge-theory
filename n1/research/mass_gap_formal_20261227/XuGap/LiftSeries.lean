import XuGap.LiftBand

/-!
# Continuation of every translated column, with all output energies
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {m : ℕ} {C : ℝ} (T : LowerTransfer X m C)

theorem lift_summable (hc : 0 ≤ C) : Summable fun j : ℕ => C * (1/(1+(j:ℝ))^2) :=
  summable_of_sum_range_le (fun j => by positivity) (band_series hc)

theorem LowerTransfer.bound (f : TimeTest) (j : ℕ) (t : ℝ) :
    ‖T.part f j t‖ ≤ liftCost C m f * (1/(1+(j:ℝ))^2) :=
  (le_mul_of_one_le_left (norm_nonneg _) (by simp : 1 ≤ 1+(j:ℝ))).trans (T.moment f j t)

theorem LowerTransfer.summable (f : TimeTest) (t : ℝ) :
    Summable (fun j => T.part f j t) :=
  .of_norm_bounded _ (lift_summable (liftCost_nonneg T.nonneg m f)) (fun j => T.bound f j t)

def LowerTransfer.translate (f : TimeTest) (t : ℝ) := ∑' j, T.part f j t

theorem LowerTransfer.norm (f : TimeTest) (t : ℝ) :
    ‖T.translate f t‖ ≤ 2 * liftCost C m f := by
  have a := liftCost_nonneg T.nonneg m f
  refine le_of_tendsto (T.summable f t).hasSum.tendsto_sum_nat.norm ?_
  exact Eventually.of_forall fun n =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => T.bound f j t).trans (band_series a n))

def LowerTransfer.orbit (f : TimeTest) (j : ℕ) (z : ℂ) :=
  NormedSpace.exp ℂ (z • T.flow j) (T.part f j 0)

theorem LowerTransfer.real (f : TimeTest) (j : ℕ) (t : ℝ) :
    T.orbit f j t = T.part f j t := by
  unfold orbit part
  rw [← ContinuousLinearMap.integral_comp_comm _ (T.integrable f j 0)]
  simp_rw [map_smul,add_zero,lift_exp_eq _ _ (T.derivative j)]

theorem LowerTransfer.orbit_bound (f : TimeTest) (j : ℕ) (z : ℂ) (hz : z ∈ upperTime) :
    ‖T.orbit f j z‖ ≤ Real.exp ‖z‖ * ‖T.part f j 0‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((T.band j).bound z hz) (norm_nonneg _))

theorem LowerTransfer.orbit_deriv (f : TimeTest) (j : ℕ) (z : ℂ) :
    HasDerivAt (T.orbit f j) (T.flow j (T.orbit f j z)) z := by
  simpa only [orbit, ContinuousLinearMap.mul_apply,map_zero,add_zero] using
    (hasDerivAt_exp_smul_const' (T.flow j) z).clm_apply (hasDerivAt_const z (T.part f j 0))

theorem LowerTransfer.extend (f : TimeTest) (z : ℂ) (hz : z ∈ upperTime) :
    ∃ v, HasDerivWithinAt (fun w => ∑' j, T.orbit f j w) v upperTime z := by
  let d (j : ℕ) (w : ℂ) := T.flow j (T.orbit f j w)
  refine ⟨_,upper_series (d := d) (T.orbit_deriv f) ?_ ?_ z hz⟩
  · intro w hw
    exact .of_norm_bounded _ ((lift_summable (liftCost_nonneg T.nonneg m f)).mul_left (Real.exp ‖w‖))
      (fun j => (T.orbit_bound f j w hw).trans
        (mul_le_mul_of_nonneg_left (T.bound f j 0) (by positivity)))
  intro R _
  refine ⟨_,(lift_summable (liftCost_nonneg T.nonneg m f)).mul_left (Real.exp R),?_⟩
  intro j w hw hR
  refine ((T.flow j).le_opNorm _).trans ((mul_le_mul (T.band j).norm
    (T.orbit_bound f j w hw) (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul (Real.exp_le_exp.mpr hR) (T.moment f j 0) (by positivity) (by positivity)

theorem LowerTransfer.propagate (S : Submodule ℂ X) (hc : IsClosed (S : Set X))
    (f : TimeTest) {r : ℝ} (hr : 0 < r) (h : ∀ t, |t| < r → T.translate f t ∈ S)
    (t : ℝ) : T.translate f t ∈ S := by
  have k (u : ℝ) : (∑' j, T.orbit f j (u:ℂ)) = T.translate f u := by
    simp only [T.real,translate]
  rw [← k]
  exact upper_submodule S hc hr (T.extend f) (fun u hu => by rw [k]; exact h u hu) t

#print axioms XuGap.lift_summable
#print axioms XuGap.LowerTransfer.bound
#print axioms XuGap.LowerTransfer.summable
#print axioms XuGap.LowerTransfer.norm
#print axioms XuGap.LowerTransfer.real
#print axioms XuGap.LowerTransfer.orbit_bound
#print axioms XuGap.LowerTransfer.orbit_deriv
#print axioms XuGap.LowerTransfer.extend
#print axioms XuGap.LowerTransfer.propagate

end XuGap
