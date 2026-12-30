import Shell.Words

/-! # Scaled profiles

`Scaled r z χ h` means `h(y) = r⁻⁴ χ((y - z)/r)`. For small `r` the support of `h` lies near `z`. The scaled profile at `z` is the translate of the
one at the origin. The derivative of `F((y - z)/r)` is `r³` times the scaled derivative of `F`. -/

noncomputable section

open scoped SchwartzMap Topology
open MeasureTheory Filter Metric SchwartzKernel
open GoT (Test Theory E4)
open LatticeGap.Xi (Word tests partialT Scaled)

namespace Shell

theorem scaled_unique {r : ℝ} {z : E4} {χ h h' : Test} (e : Scaled r z χ h) (e' : Scaled r z χ h') : h = h' := by
  ext y; rw [e, e']

theorem scaled_tr {r : ℝ} {z : E4} {χ h h0 : Test} (e : Scaled r z χ h) (e0 : Scaled r 0 χ h0) : h = tr h0 z := by
  ext y; rw [e, tr_apply, e0, sub_zero]

/-- The support of a scaled profile. -/
theorem scaled_sub {r : ℝ} (hr : 0 < r) {z : E4} {χ h : Test} (e : Scaled r z χ h) {R s : ℝ} (hR : tsupport χ ⊆ closedBall 0 R) (hs : r * R ≤ s) :
    tsupport h ⊆ closedBall z s := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [Function.mem_support, e] at hy
  have := hR (subset_tsupport _ (right_ne_zero_of_mul hy))
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr] at this
  rw [mem_closedBall, dist_eq_norm]
  exact this.trans hs

/-- Every compactly supported function has its support in a ball of positive radius. -/
theorem exists_radius {χ : Test} (h : HasCompactSupport χ) : ∃ R > 0, tsupport χ ⊆ closedBall 0 R := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩

section
variable {r : ℕ → ℝ} (r0 : ∀ j, 0 < r j) (rl : Tendsto r atTop (𝓝 0))

include rl in
theorem eventually_small {R s : ℝ} (hs : 0 < s) : ∀ᶠ j in atTop, r j * R ≤ s := by
  have := rl.mul_const R
  rw [zero_mul] at this
  exact this.eventually_le_const hs

include r0 rl in
/-- The supports of the scaled profiles shrink to their centers, uniformly. -/
theorem scaled_shrink {χ : Test} (hχ : HasCompactSupport χ) {h : ℕ → E4 → Test} (e : ∀ j z, Scaled (r j) z χ (h j z)) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ j in atTop, ∀ z, tsupport (h j z) ⊆ closedBall z s := by
  obtain ⟨R, -, hR⟩ := exists_radius hχ
  filter_upwards [eventually_small rl (R := R) hs] with j hj z using scaled_sub (r0 j) (e j z) hR hj

end

theorem scaled_compact {r : ℝ} (hr : 0 < r) {z : E4} {χ h : Test} (e : Scaled r z χ h) (c : HasCompactSupport χ) : HasCompactSupport h := by
  obtain ⟨R, -, hR⟩ := exists_radius c
  exact (isCompact_closedBall z (r * R)).of_isClosed_subset (isClosed_tsupport _) (scaled_sub hr e hR le_rfl)

/-- The `L¹` norm does not depend on the scale. -/
theorem scaled_norm {r : ℝ} (hr : 0 < r) {χ h : Test} (e : Scaled r 0 χ h) : ∫ x, ‖h x‖ = ∫ x, ‖χ x‖ := by
  have a (y : E4) : ‖h y‖ = (r ^ 4)⁻¹ * ‖χ (r⁻¹ • y)‖ := by
    rw [e, sub_zero, norm_mul]; congr 1
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  simp only [a]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun y => ‖χ y‖) r⁻¹]
  have f : Module.finrank ℝ E4 = 4 := by simp
  rw [f, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Scaled profiles with disjoint supports have disjoint supports. -/
theorem scaled_disjoint {r : ℝ} {z : E4} {χ₁ χ₂ h₁ h₂ : Test} (e₁ : Scaled r z χ₁ h₁) (e₂ : Scaled r z χ₂ h₂)
    (d : Disjoint (tsupport χ₁) (tsupport χ₂)) : Disjoint (tsupport h₁) (tsupport h₂) := by
  have sub {χ h : Test} (e : Scaled r z χ h) : tsupport h ⊆ (fun x : E4 => r⁻¹ • (x - z)) ⁻¹' tsupport χ :=
    closure_minimal (fun y hy => subset_tsupport _ (by
      rw [Function.mem_support, e] at hy
      exact right_ne_zero_of_mul hy)) ((isClosed_tsupport _).preimage (by fun_prop))
  exact (d.preimage _).mono (sub e₁) (sub e₂)

/-- `F((y - z)/r)`. -/
def cutoff (F : Test) (r : ℝ) (z : E4) (h : Test) : Prop := ∀ y, h y = F (r⁻¹ • (y - z))

theorem exists_cut {r : ℝ} (hr : 0 < r) (z : E4) (F : Test) : ∃ h : Test, cutoff F r z h := by
  obtain ⟨h, e⟩ := LatticeDag.Xi.exists_scaled hr z F
  refine ⟨((r ^ 4 : ℝ) : ℂ) • h, fun y => ?_⟩
  rw [SchwartzMap.smul_apply, e, smul_eq_mul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast (pow_pos hr 4).ne'), one_mul]

theorem cutoff_sub {r : ℝ} (hr : 0 < r) {z : E4} {F h : Test} (e : cutoff F r z h) {R s : ℝ} (hR : tsupport F ⊆ closedBall 0 R) (hs : r * R ≤ s) :
    tsupport h ⊆ closedBall z s := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [Function.mem_support, e] at hy
  have := hR (subset_tsupport _ hy)
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr] at this
  rw [mem_closedBall, dist_eq_norm]
  exact this.trans hs

/-- `∂_μ F((y - z)/r) = r³ (∂_μ F)^{r,z}`. -/
theorem partial_cutoff {r : ℝ} (hr : 0 < r) {z : E4} {F H h : Test} (e : cutoff F r z H) (μ : Fin 4) (e' : Scaled r z (partialT μ F) h) :
    partialT μ H = ((r ^ 3 : ℝ) : ℂ) • h := by
  ext y
  rw [SchwartzMap.smul_apply, e', LatticeDag.Xi.partial_apply, LatticeDag.Xi.partial_apply]
  have q : (H : E4 → ℂ) = F ∘ fun y => r⁻¹ • (y - z) := funext e
  have d1 : HasFDerivAt (fun y : E4 => r⁻¹ • (y - z)) (r⁻¹ • ContinuousLinearMap.id ℝ E4) y :=
    ((hasFDerivAt_id y).sub_const z).const_smul r⁻¹
  have d2 := ((F.smooth 1).differentiable le_rfl (r⁻¹ • (y - z))).hasFDerivAt.comp y d1
  rw [q, d2.fderiv]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, ContinuousLinearMap.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp
  ring

end Shell
