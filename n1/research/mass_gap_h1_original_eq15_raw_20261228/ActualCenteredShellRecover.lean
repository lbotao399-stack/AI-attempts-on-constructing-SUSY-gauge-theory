import XuGap.RecoverCentered
noncomputable section
open Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Momentum→H→L[ℂ] H}

theorem actualCenteredShell_recover (a : RegularBand A) (g : 𝓢(Momentum,ℂ))
    {τ : ℕ→ℝ} (hp : ∀ j, 0<τ j) (ht : Tendsto τ atTop (𝓝 0))
    (hConst : ∀ (j : ℕ) (u v : H),
      ExcludesConstant (fun x => ⟪u,shellRead g (τ j) (fun y => A (x+y)) v⟫_ℂ))
    {C q : ℝ} (hq : 0≤q) (hq' : q<1)
    (h : ∀ j x, ‖shellRead g (τ j) (fun y => A (x+y))-
      shellRead g (τ (j+1)) (fun y => A (x+y))‖≤C*q^j) :
    Tendsto (fun j => shellRead g (τ j) A) atTop (𝓝 0) ∧
      ∀ j, ‖shellRead g (τ j) A‖≤C*q^j/(1-q) := by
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
  have hd : Tendsto (fun j => C*q^j/(1-q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul C).div_const (1-q)
  have hZ : Z=0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    let z := ⟪u,Z v⟫_ℂ
    have hc : ExcludesConstant (fun _ => z) := by
      refine ExcludesConstant.limit (fun j => hConst j u v)
        (δ:=fun j => ‖u‖*((C*q^j/(1-q))*‖v‖))
        (by simpa using (hd.mul_const ‖v‖).const_mul ‖u‖) ?_
      intro j x
      unfold z
      rw [← inner_sub_right,← ContinuousLinearMap.sub_apply]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_of_opNorm_le _ (hu j x) v) (norm_nonneg _))
    have hz := hc z 0 (fun _ => by simp)
    rw [ContinuousLinearMap.zero_apply,inner_zero_right]
    exact norm_le_zero_iff.mp hz
  subst Z
  exact ⟨hz,fun j => by simpa only [h0,sub_zero] using hu j 0⟩

#print axioms XuGap.actualCenteredShell_recover
end XuGap
