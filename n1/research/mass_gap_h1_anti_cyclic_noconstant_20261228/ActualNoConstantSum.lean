import XuGap.CenterSum
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A:Momentum→H→L[ℂ] H} (a:RegularBand A)
    (hExclude:∀ (g:𝓢(Momentum,ℂ)) (τ:ℝ),0<τ→∀ u v:H,
      ExcludesConstant (fun x=>⟪u,shellRead g τ (fun y=>A (x+y)) v⟫_ℂ))
include a hExclude in
theorem actualNoConstant_recover (g : 𝓢(Momentum, ℂ)) {τ : ℕ → ℝ}
    (hp : ∀ j, 0 < τ j) (ht : Tendsto τ atTop (𝓝 0))
    {C q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ j x, ‖shellRead g (τ j) (fun y => A (x+y)) -
      shellRead g (τ (j+1)) (fun y => A (x+y))‖ ≤ C*q^j) :
    Tendsto (fun j => shellRead g (τ j) A) atTop (𝓝 0) ∧
      ∀ j, ‖shellRead g (τ j) A‖ ≤ C*q^j / (1-q) := by
  let U (x : Momentum) (j : ℕ) := shellRead g (τ j) (fun y => A (x+y))
  have hh (x : Momentum) (j : ℕ) : dist (U x j) (U x (j+1)) ≤ C*q^j := by
    rw [dist_eq_norm]
    exact h j x
  have h0 : U 0 = fun j => shellRead g (τ j) A := by simp [U]
  obtain ⟨Z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq' (hh 0))
  rw [h0] at hz
  have he (x : Momentum) : Tendsto (U x) atTop (𝓝 Z) := by
    simpa [U] using (a.shell_shift g x hp ht).add hz
  have hu (j : ℕ) (x : Momentum) : ‖U x j - Z‖ ≤ C*q^j / (1-q) := by
    rw [← dist_eq_norm]
    exact dist_le_of_le_geometric_of_tendsto _ _ hq' (hh x) (he x) j
  have hd : Tendsto (fun j : ℕ => C*q^j/(1-q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul C).div_const (1-q)
  have e:Z=0:=by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    let z:=⟪u,Z v⟫_ℂ
    have hc:ExcludesConstant (fun _=>z):=by
      refine ExcludesConstant.limit (fun j=>hExclude g (τ j) (hp j) u v)
        (δ:=fun j=>‖u‖*(C*q^j/(1-q)*‖v‖)) (by simpa using (hd.mul_const ‖v‖).const_mul ‖u‖) ?_
      intro j x
      unfold z
      rw [←inner_sub_right,←ContinuousLinearMap.sub_apply]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_of_opNorm_le _ (hu j x) v) (norm_nonneg _))
    have h0:=hc z 0 (fun _=>by simp)
    rw [ContinuousLinearMap.zero_apply,inner_zero_right]
    exact norm_le_zero_iff.mp h0
  subst Z
  exact ⟨hz,fun j=>by simpa only [h0,sub_zero] using hu j 0⟩

include a hExclude in
theorem actualNoConstant_sum {e C q:ℝ} (S:TransferBand e A)
    (he : 0 < e) (hq : 0 < q)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ e →
      ‖shellRead centerRing.test τ A‖ ≤ C*(τ/e)^q) :
    Tendsto (fun j => shellRead centerTest.test (shrinkingTransfer e j) A) atTop (𝓝 0) ∧
      ‖A 0‖ ≤ C / (1 - (1/4:ℝ)^q) := by
  have hh (j : ℕ) (x : Momentum) :
      ‖shellRead centerTest.test (shrinkingTransfer e j) (fun y => A (x+y)) -
        shellRead centerTest.test (shrinkingTransfer e (j+1)) (fun y => A (x+y))‖ ≤
        C*((1/4:ℝ)^q)^j := by
    rw [S.translate a,S.translate a,← map_sub,
      shrinkingTransfer_succ,S.step,← shrinkingTransfer_ratio he]
    refine ((S.shift x).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (S.norm x)).trans (h _ (shrinkingTransfer_pos he j) ?_))
    exact mul_le_of_le_one_right he.le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨ht,hb⟩ := actualNoConstant_recover a hExclude centerTest.test (shrinkingTransfer_pos he)
    (shrinkingTransfer_limit e) (by positivity)
    (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hq) hh
  specialize hb 0
  rw [show shrinkingTransfer e 0 = e by simp [shrinkingTransfer],S.plateau he,
    pow_zero,mul_one] at hb
  exact ⟨ht,hb⟩
#print axioms XuGap.actualNoConstant_recover
#print axioms XuGap.actualNoConstant_sum
end XuGap
