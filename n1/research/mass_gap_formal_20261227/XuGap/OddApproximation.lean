import XuGap.OddScale

/-!
# The short time column is an operator norm limit of compact regularizations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} {r E : ℝ}
    {e : GapScale} {D : ℝ → H →L[ℂ] H} {C : ℝ} {m : ℕ}
    (b : ContDiffBump (0:Spatial)) {Ω : H} (hg : S.cut 0 Ω = Ω)
    (w : LiftGrowth (S.cut e) (sliceOrigin D e) m C)

def spaceBump (n : ℕ) : ContDiffBump (0 : Spatial) :=
  ⟨(1/2:ℝ)^n/2,(1/2:ℝ)^n,by positivity,by linarith [show 0 < (1/2:ℝ)^n by positivity]⟩

theorem spaceBump_bound (n : ℕ) : (spaceBump n).rOut ≤ 1 :=
  pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)

theorem spatialAverage_limit (S : JointSpectrum H) (D : ℝ → H →L[ℂ] H)
    (e : GapScale) (j : ℕ) (t : ℝ) :
    Tendsto (fun n => spatialAverage S D (spaceBump n) e j 0 t) atTop
      (𝓝 (spatialBlock S D e j 0 t 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let U := spatialBlock S D e j 0 t
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    ((spatialBlock_cont S D e j 0 t).continuousAt (x := 0)) (ε/2) (by positivity)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  let a := spaceBump n
  have hsub : spatialAverage S D a e j 0 t - U 0 =
      ∫ x, a.normed volume x • (U x - U 0) := by
    simp only [smul_sub]
    rw [integral_sub (spatialAverage_integrable S D a e j 0 t)
      (a.integrable_normed.smul_const _),a.integral_normed_smul]
    rfl
  rw [dist_eq_norm,hsub]
  refine (bump_norm a (U := fun x => U x - U 0) (K := ε/2) ?_).trans_lt (by linarith)
  intro x hx
  rw [← dist_eq_norm]
  exact (h (by rw [dist_zero_right]; exact hx.trans_lt hn)).le

theorem JointSpectrum.odd_average (D : ℝ → H →L[ℂ] H) (j : ℕ) (t : ℝ) :
    (S.oddCuts hg e).block (fun k => spatialAverage S D b e k 0 0) j t =
      spatialAverage S D b e j 0 t := by
  rw [spatialAverage_motion S D b e j 0 t]
  change clockMotion S _ _ ((S.rescale e).resolution.band j *
    spatialAverage S D b e j 0 0 * S.cut e) t = _
  rw [spatialAverage_left,spatialAverage_right]

theorem LiftGrowth.regularized_part (f : TimeTest) (j : ℕ) :
    Tendsto (fun n => ((S.oddCuts hg e).transfer (w.average (spaceBump n))).part f j 0) atTop
      (𝓝 (((S.oddCuts hg e).transfer w).part f j 0)) := by
  let p := S.oddCuts hg e
  simp_rw [(S.oddCuts hg e).term,JointSpectrum.odd_average,JointSpectrum.odd_block]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖f t‖ * (C*(1+(j:ℝ))^m))
  · exact Eventually.of_forall fun n => by
      have h := (p.integrable (w.average (spaceBump n)) f j).aestronglyMeasurable
      simpa only [p,JointSpectrum.odd_average] using h
  · refine Eventually.of_forall fun n => Eventually.of_forall fun t => ?_
    rw [norm_smul (f t) (spatialAverage S D (spaceBump n) e j 0 t),
      ← JointSpectrum.odd_average (spaceBump n) hg]
    exact mul_le_mul_of_nonneg_left ((p.bound _ _ _).trans ((w.average (spaceBump n)).poly j))
      (norm_nonneg _)
  · exact f.integrable.norm.mul_const _
  exact Eventually.of_forall fun t => tendsto_const_nhds.smul (spatialAverage_limit S D e j t)

theorem LiftGrowth.regularized_column (f : TimeTest) :
    Tendsto (fun n => (S.oddCuts hg e).column (w.average (spaceBump n)) f) atTop
      (𝓝 ((S.oddCuts hg e).column w f)) := by
  apply tendsto_tsum_of_dominated_convergence (lift_summable (liftCost_nonneg w.nonneg m f))
    (w.regularized_part hg f)
  exact Eventually.of_forall fun n j =>
    ((S.oddCuts hg e).transfer (w.average (spaceBump n))).bound f j 0

#print axioms XuGap.spaceBump_bound
#print axioms XuGap.spatialAverage_limit
#print axioms XuGap.JointSpectrum.odd_average
#print axioms XuGap.LiftGrowth.regularized_part
#print axioms XuGap.LiftGrowth.regularized_column

end XuGap
