import SelectedSector.LimitImage

/-! Convergence of the charge and highest-weight tests can be used in
operator norm. The action on a fixed free primitive only needs pointwise
convergence. The shell distance is required at late levels. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Z B : Submodule ℂ E}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [FiniteDimensional ℂ H] in
theorem moving_error {f : ℕ → H →L[ℂ] V} {a : H →L[ℂ] V} (hf : Tendsto f atTop (𝓝 a))
    {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1) :
    Tendsto (fun n => f n (u n) - a (u n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (hf.sub_const a).norm
  rw [sub_self,norm_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards with n
  simpa only [hu,mul_one,ContinuousLinearMap.sub_apply] using (f n-a).le_opNorm (u n)

omit [FiniteDimensional ℂ H] in
theorem moving_kernel {f : ℕ → H →L[ℂ] V} {a : H →L[ℂ] V} (hf : Tendsto f atTop (𝓝 a))
    {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1) (h0 : ∀ n, f n (u n) = 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : H} (hx : Tendsto (u ∘ φ) atTop (𝓝 x)) :
    a x = 0 := by
  have h := (moving_error hf hu).comp hφ.tendsto_atTop
  have hk := h.add ((a.continuous.tendsto x).comp hx)
  simp only [Function.comp_def,sub_add_cancel,h0,zero_add] at hk
  exact tendsto_nhds_unique hk tendsto_const_nhds

omit [FiniteDimensional ℂ H] in
theorem moving_shell {f : ℕ → H →L[ℂ] H} {a : H →L[ℂ] H} (hf : Tendsto f atTop (𝓝 a))
    {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1) {T : ℕ → E →ₗ[ℂ] H}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ v ∈ B.map (T n), ‖v - f n (u n)‖ ≤ r n) :
    ∃ v : ℕ → H, (∀ n, v n ∈ B.map (T n)) ∧
      Tendsto (fun n => v n - a (u n)) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have hs (n : ℕ) : ∃ v ∈ B.map (T n), m ≤ n → ‖v - f n (u n)‖ ≤ r n := by
    by_cases he : m ≤ n
    · obtain ⟨v,hv,e⟩ := hm n he
      exact ⟨v,hv,fun _ => e⟩
    exact ⟨0,Submodule.zero_mem _,fun e => (he e).elim⟩
  choose v hv e using hs
  have ht : Tendsto (fun n => v n - f n (u n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop m).mono e) hr)
  refine ⟨v,hv,?_⟩
  simpa only [sub_add_sub_cancel,zero_add] using ht.add (moving_error hf hu)

#print axioms XuGap.SelectedSector.moving_error
#print axioms XuGap.SelectedSector.moving_kernel
#print axioms XuGap.SelectedSector.moving_shell
end XuGap.SelectedSector
