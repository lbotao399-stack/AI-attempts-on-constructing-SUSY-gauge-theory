import GapAverage.Port.PointForm.Decay

/-! # Shrinking densities, with functionals that change along the sequence

`limit_bound` and `limit_tendsto` are the local form of `Tame.exists_limit`: only the values on atoms with windows near the point matter, and the functional may
depend on the index. They are used twice, once for each field of a product. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology InnerProductSpace

open MeasureTheory Filter Complex Metric Module

namespace PointForm

open SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A window with small support. -/
theorem exists_small_window {R : ℝ} (hR : 0 < R) : ∃ g : 𝓢(V, ℂ), HasCompactSupport g ∧ tsupport g ⊆ closedBall 0 R ∧ ∫ x, g x * g x = 1 := by
  let φ : ContDiffBump (0 : V) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have c : Continuous fun x => φ x * φ x := φ.continuous.mul φ.continuous
  have I : 0 < ∫ x, φ x * φ x := by
    refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero (φ.hasCompactSupport.mul_left) (fun x => mul_self_nonneg _) (x := 0) ?_
    have : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    rw [this]; norm_num
  set r := ∫ x, φ x * φ x with hr
  have hs : ContDiff ℝ ∞ fun x => (((√r)⁻¹ * φ x : ℝ) : ℂ) := ofRealCLM.contDiff.comp (contDiff_const.mul φ.contDiff)
  have hc : HasCompactSupport fun x => (((√r)⁻¹ * φ x : ℝ) : ℂ) :=
    (φ.hasCompactSupport.mul_left (f := fun _ => (√r)⁻¹)).comp_left (g := fun t : ℝ => (t : ℂ)) ofReal_zero
  refine ⟨ofCompact _ hs hc, hc, ?_, ?_⟩
  · refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have : φ x ≠ 0 := fun h0 => hx (by rw [ofCompact_apply, h0, mul_zero, ofReal_zero])
    have := φ.support_eq ▸ (Function.mem_support.mpr this)
    exact ball_subset_closedBall this
  simp only [ofCompact_apply]
  have e : ∀ x, (((√r)⁻¹ * φ x : ℝ) : ℂ) * (((√r)⁻¹ * φ x : ℝ) : ℂ) = ((r⁻¹ * (φ x * φ x) : ℝ) : ℂ) := fun x => by
    rw [← ofReal_mul]; congr 1
    have : (√r)⁻¹ * (√r)⁻¹ = r⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt I.le]
    rw [← this]; ring
  simp_rw [e]
  rw [integral_complex_ofReal, integral_const_mul, ← hr, inv_mul_cancel₀ I.ne', ofReal_one]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The support of an atom. -/
theorem tsupport_atom {g : 𝓢(V, ℂ)} {R : ℝ} (hg : tsupport g ⊆ closedBall 0 R) (a : V × V) : tsupport (atom g a) ⊆ closedBall a.1 R := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have := hg (subset_tsupport _ (left_ne_zero_of_mul (show g (x - a.1) * wave a.2 x ≠ 0 from hx)))
  rwa [mem_closedBall_zero_iff, ← dist_eq_norm] at this

/-- The transform vanishes unless the window is near the point. -/
theorem Shrinks.near_of_amb {p : V} {f : ℕ → 𝓢(V, ℂ)} (h : Shrinks p f) {g : 𝓢(V, ℂ)} {R ρ : ℝ} (hg : tsupport g ⊆ closedBall 0 R) {n : ℕ}
    (hn : R + 1 / (n + 1) ≤ ρ) {a : V × V} (ha : amb g (f n) a ≠ 0) : a.1 ∈ closedBall p ρ := by
  by_contra far
  refine ha ?_
  rw [amb_eq, ← integral_zero V ℂ (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_contra h0
  have h1 := (h n).2.2 (subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
  have h2 := hg (subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h0)))
  rw [mem_closedBall] at h1
  rw [mem_closedBall_zero_iff, ← dist_eq_norm, dist_comm] at h2
  exact far (mem_closedBall.mpr ((dist_triangle _ x _).trans (by linarith)))

section

variable {g : 𝓢(V, ℂ)} (hg : HasCompactSupport g) (h1 : ∫ x, g x * g x = 1) {R ρ D : ℝ} (hR : tsupport g ⊆ closedBall 0 R) (D0 : 0 ≤ D) {p : V}

include hR D0

theorem shrink_dominated {f : ℕ → 𝓢(V, ℂ)} (hf : Shrinks p f) {n : ℕ} (hn : R + 1 / (n + 1) ≤ ρ) (L : 𝓢(V, ℂ) →L[ℂ] ℂ)
    (hL : ∀ a : V × V, a.1 ∈ closedBall p ρ → ‖L (atom g a)‖ ≤ D * (wt a ^ dm V)⁻¹) (a : V × V) :
    ‖amb g (f n) a * L (atom g a)‖ ≤ sn 0 g * D * (wt a ^ dm V)⁻¹ := by
  by_cases h0 : amb g (f n) a = 0
  · rw [h0, zero_mul, norm_zero]
    have := sn_nonneg 0 g
    have := wt_pos a
    positivity
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (hf.amb_le g n a) (hL a (hf.near_of_amb hR hn h0)) (norm_nonneg _) (sn_nonneg _ _)

include hg h1

/-- A bound that does not depend on the density. -/
theorem limit_bound {f : ℕ → 𝓢(V, ℂ)} (hf : Shrinks p f) {n : ℕ} (hn : R + 1 / (n + 1) ≤ ρ) (L : 𝓢(V, ℂ) →L[ℂ] ℂ)
    (hL : ∀ a : V × V, a.1 ∈ closedBall p ρ → ‖L (atom g a)‖ ≤ D * (wt a ^ dm V)⁻¹) :
    ‖L (f n)‖ ≤ sn 0 g * D * ∫ a : V × V, (wt a ^ dm V)⁻¹ := by
  rw [← reproduce g hg (f n) h1 L, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (integrable_wt.const_mul _) (Eventually.of_forall (shrink_dominated hR D0 hf hn L hL))

/-- The limit along a shrinking density. -/
theorem limit_tendsto (hρ : R < ρ) {f : ℕ → 𝓢(V, ℂ)} (hf : Shrinks p f) (L : ℕ → 𝓢(V, ℂ) →L[ℂ] ℂ) (l : V × V → ℂ)
    (hL : ∀ᶠ n in atTop, ∀ a : V × V, a.1 ∈ closedBall p ρ → ‖L n (atom g a)‖ ≤ D * (wt a ^ dm V)⁻¹)
    (hl : ∀ a : V × V, a.1 ∈ closedBall p ρ → Tendsto (fun n => L n (atom g a)) atTop (𝓝 (l a))) :
    Tendsto (fun n => L n (f n)) atTop (𝓝 (∫ a, g (p - a.1) * wave (-a.2) p * l a)) := by
  have e (n : ℕ) : L n (f n) = ∫ a, amb g (f n) a * L n (atom g a) := (reproduce g hg (f n) h1 (L n)).symm
  simp only [e]
  have small : ∀ᶠ n : ℕ in atTop, R + 1 / ((n : ℝ) + 1) ≤ ρ := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_add R
    rw [add_zero] at this
    exact (this.eventually_lt tendsto_const_nhds hρ).mono fun _ h => h.le
  refine tendsto_integral_filter_of_dominated_convergence (fun a => sn 0 g * D * (wt a ^ dm V)⁻¹) (Eventually.of_forall fun n => ?_) ?_
    (integrable_wt.const_mul _) (Eventually.of_forall fun a => ?_)
  · exact ((continuous_amb g (f n)).mul ((L n).continuous.comp (continuous_atom g hg))).aestronglyMeasurable
  · filter_upwards [hL, small] with n h2 h3
    exact Eventually.of_forall (shrink_dominated hR D0 hf h3 (L n) h2)
  · by_cases ha : a.1 ∈ closedBall p ρ
    · exact (hf.amb_tendsto g a).mul (hl a ha)
    · have z : g (p - a.1) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h0 => ha ?_
        have := hR h0
        rw [mem_closedBall_zero_iff, ← dist_eq_norm, dist_comm] at this
        exact mem_closedBall.mpr (this.trans hρ.le)
      rw [z, zero_mul, zero_mul]
      refine tendsto_const_nhds.congr' (small.mono fun n h3 => ?_)
      by_contra ne
      exact ha (hf.near_of_amb hR h3 (left_ne_zero_of_mul (Ne.symm ne)))

end

end PointForm
