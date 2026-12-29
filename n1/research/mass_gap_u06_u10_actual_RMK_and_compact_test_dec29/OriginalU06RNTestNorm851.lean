import XuGap.OriginalU06RNTestDifference851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)

theorem originalU06RNColumnNormDiff851 (f g:SpaceTest) (j:ℕ):
    ‖(originalU06RNFullRegister851 M f).cols j-(originalU06RNFullRegister851 M g).cols j‖≤
      2*(originalU06ExplicitTestConstant851 M (f-g) (2+M.degree)*2^M.degree*(1+(j:ℝ))^(2+M.degree)) := by
  let A:=(originalU06RNFullRegister851 M f).cols j-(originalU06RNFullRegister851 M g).cols j
  let C:=originalU06ExplicitTestConstant851 M (f-g) (2+M.degree)*2^M.degree*(1+(j:ℝ))^(2+M.degree)
  have hC:0≤C:=by unfold C;have h:=originalU06ExplicitTestConstant_nonneg851 M (f-g) (2+M.degree);positivity
  change ‖A‖≤2*C
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply le_of_tendsto (S.resolution.exhaustive (A v)).norm
  apply Eventually.of_forall
  intro n
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ k∈Finset.range n,C*‖v‖*(1/(1+(k:ℝ))^2):=by
      apply Finset.sum_le_sum
      intro k hk
      rw [←ContinuousLinearMap.mul_apply]
      refine ((S.resolution.band k*A).le_opNorm v).trans ?_
      rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_comm ‖S.resolution.band k*A‖] using originalU06RNColumn_weightDiff851 M f g 2 j k) (norm_nonneg _)
    _≤2*(C*‖v‖):=band_series (mul_nonneg hC (norm_nonneg _)) n
    _=_:=by ring

omit [CompleteSpace H] in
theorem originalU06ExplicitTestConstant_cont851 (r:ℕ):
    Continuous (fun f:SpaceTest=>originalU06ExplicitTestConstant851 M f r):=by
  unfold originalU06ExplicitTestConstant851
  exact ((continuous_const.mul (blockTest_continuous volume (axis 0) r)).mul continuous_const)

omit [CompleteSpace H] in
theorem originalU06ExplicitTestConstant_zero851 (r:ℕ):
    originalU06ExplicitTestConstant851 M 0 r=0:=by simp [originalU06ExplicitTestConstant851]

theorem originalU06RNColumnTestTendsto851 {f:SpaceTest} {g:ℕ→SpaceTest}
    (h:Tendsto g atTop (𝓝 f)) (p j k:ℕ):
    Tendsto (fun n=>(1+(k:ℝ))^p*‖S.resolution.band k*((originalU06RNFullRegister851 M (g n)).cols j-
      (originalU06RNFullRegister851 M f).cols j)‖) atTop (𝓝 0):=by
  have hc: Tendsto (fun n=>originalU06ExplicitTestConstant851 M (g n-f) (p+M.degree)) atTop (𝓝 0):=by
    have hh: Tendsto (fun n=>g n-f) atTop (𝓝 (0:SpaceTest)):=by simpa using h.sub_const f
    simpa only [originalU06ExplicitTestConstant_zero851] using
      (originalU06ExplicitTestConstant_cont851 M (p+M.degree)).continuousAt.tendsto.comp hh
  refine squeeze_zero (fun _=>by positivity) (fun n=>originalU06RNColumn_weightDiff851 M (g n) f p j k) ?_
  simpa only [zero_mul] using (hc.mul_const (2^M.degree:ℝ)).mul_const ((1+(j:ℝ))^(p+M.degree))

#print axioms originalU06RNColumnNormDiff851
#print axioms originalU06ExplicitTestConstant_cont851
#print axioms originalU06RNColumnTestTendsto851
end
end XuGap.NativeSchwartz
