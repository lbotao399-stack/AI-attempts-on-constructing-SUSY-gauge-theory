import XuGap.LiftLocal
import XuGap.ShortTime

/-!
# Density of short time tests in the full column norm
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {m : ℕ} {C : ℝ} (T : LowerTransfer X m C)

theorem LowerTransfer.short_error (g : TimeTest) {ε δ : ℝ}
    (h : ∀ t, |t| < δ → ‖T.translate g t - T.translate g 0‖ ≤ ε)
    (b : ContDiffBump (0 : ℝ)) (hb : b.rOut ≤ δ) :
    ‖(∫ t, timeBump b t • T.translate g t) - T.translate g 0‖ ≤ ε := by
  let U := T.translate g
  let f := b.normed (volume : Measure ℝ)
  have hc := T.continuous g
  have e : (∫ t, timeBump b t • U t) - U 0 = ∫ t, f t • (U t - U 0) := by
    change (∫ t, (f t : ℂ) • U t) - U 0 = _
    simp_rw [Complex.coe_smul,smul_sub]
    rw [integral_sub (timeAverage_integrable b hc) (timeAverage_integrable b continuous_const)]
    rw [integral_smul_const,show (∫ t, f t) = 1 from b.integral_normed,one_smul]
  rw [e]
  suffices ‖∫ t, f t • (U t - U 0)‖ ≤ ∫ t, f t * ε by
    rwa [integral_mul_const,show (∫ t, f t) = 1 from b.integral_normed,one_mul] at this
  apply norm_integral_le_of_norm_le (b.integrable_normed.mul_const _)
  filter_upwards with t
  by_cases ht : f t = 0
  · change ‖f t • _‖ ≤ f t * ε
    simp [ht]
  have hs : t ∈ Function.support (b.normed volume) := ht
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ f t from b.nonneg_normed _)]
  exact mul_le_mul_of_nonneg_left (h t (hs.trans_le hb)) (b.nonneg_normed _)

theorem LowerTransfer.dense {r : ℝ} (hr : 0 < r) (g : TimeTest) :
    T.translate g 0 ∈ (T.localRange r).topologicalClosure := by
  let S := (T.localRange r).topologicalClosure
  suffices T.translate g 0 ∈ closure (S : Set X) by
    rwa [show closure (S : Set X) = S from (T.localRange r).isClosed_topologicalClosure.closure_eq]
      at this
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (show ContinuousAt (T.translate g) 0 from (T.continuous g).continuousAt)
    (ε/2) (by positivity)
  let b : ContDiffBump (0:ℝ) :=
    ⟨min δ r / 4,min δ r / 2,by positivity,by linarith [show 0 < min δ r by positivity]⟩
  have hb : b.rOut < r := by
    change min δ r / 2 < r
    linarith [min_le_right δ r]
  refine ⟨_,T.bump_mem b hb g,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt (T.short_error g (ε := ε/2) (δ := δ) ?_ b ?_) (by linarith)
  · intro t ht
    rw [← dist_eq_norm]
    exact (h (by simpa [Real.norm_eq_abs] using ht)).le
  · change min δ r / 2 ≤ δ
    linarith [min_le_left δ r]

theorem LowerTransfer.short {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (g : TimeTest) :
    ∃ f, shortSupport r f ∧ ‖T.translate g 0 - T.translate f 0‖ < ε ∧
      ‖T.translate f 0‖ ≤ 2 * liftCost C m g + ε := by
  obtain ⟨y,⟨f,hf,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp
    (show T.translate g 0 ∈ closure (T.localRange r : Set X) from T.dense hr g) ε he
  rw [dist_eq_norm] at hy
  refine ⟨f,hf,hy,?_⟩
  have h := norm_sub_norm_le (T.translate f 0) (T.translate g 0)
  rw [norm_sub_rev] at h
  linarith [T.norm g 0]

#print axioms XuGap.LowerTransfer.short_error
#print axioms XuGap.LowerTransfer.dense
#print axioms XuGap.LowerTransfer.short

end XuGap
