import SchwartzKernel.Wave

/-! # Atoms: a window moved in space and in frequency

`atom g (y, ξ) x = g (x - y) e^{2πi⟨x,ξ⟩}`. Its seminorms grow at most like a power of `(1 + ‖y‖)(1 + ‖ξ‖)`, and it depends continuously on
`(y, ξ)` when `g` has compact support. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology InnerProductSpace Real
open MeasureTheory Filter Complex

namespace SchwartzKernel

section Weight
variable {V : Type*} [NormedAddCommGroup V]

/-- The weight in phase space. -/
def wt (a : V × V) : ℝ := (1 + ‖a.1‖) * (1 + ‖a.2‖)

theorem one_le_wt (a : V × V) : 1 ≤ wt a := by
  unfold wt; nlinarith [norm_nonneg a.1, norm_nonneg a.2, mul_nonneg (norm_nonneg a.1) (norm_nonneg a.2)]

theorem wt_pos (a : V × V) : 0 < wt a := zero_lt_one.trans_le (one_le_wt a)

theorem continuous_wt : Continuous (wt : V × V → ℝ) := by unfold wt; fun_prop
end Weight

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem shift_bound (g : 𝓢(V, ℂ)) {m n : ℕ} (h : n ≤ m) (x y : V) :
    (1 + ‖x - y‖) ^ m * ‖iteratedFDeriv ℝ n (fun x => g (x - y)) x‖ ≤ 2 ^ m * sn m g := by
  rw [iteratedFDeriv_comp_sub]; exact pow_le_sn le_rfl h g _

theorem contDiff_shift (g : 𝓢(V, ℂ)) (y : V) : ContDiff ℝ ∞ fun x => g (x - y) :=
  (g.smooth ⊤).comp (contDiff_id.sub contDiff_const)

theorem atom_aux (g : 𝓢(V, ℂ)) (m : ℕ) (a : V × V) {k n : ℕ} (hk : k ≤ m) (hn : n ≤ m) (x : V) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => g (x - a.1) * wave a.2 x) x‖ ≤
      2 ^ m * (2 ^ m * sn m g * (2 * π) ^ m) * ((1 + ‖a.1‖) * (1 + ‖a.2‖)) ^ m := by
  set d := (1 + ‖x - a.1‖) ^ m with hd
  have d0 : 0 < d := by positivity
  have s0 := sn_nonneg m g
  have h := product_bound (contDiff_shift g a.1) (contDiff_wave a.2) x (n := n) (P := 2 ^ m * sn m g / d)
    (Q := (2 * π) ^ m * (1 + ‖a.2‖) ^ m)
    (fun i hi => by rw [le_div_iff₀ d0, mul_comm]; exact shift_bound g (hi.trans hn) x a.1)
    (fun i hi => norm_wave_le (hi.trans hn))
  have w : ‖x‖ ^ k ≤ (1 + ‖a.1‖) ^ m * d := by
    rw [hd, ← mul_pow]
    calc ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x]) _
      _ ≤ (1 + ‖x‖) ^ m := pow_le_pow_right₀ (by linarith [norm_nonneg x]) hk
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (one_add_split x a.1) _
  have t : (2 : ℝ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hn
  calc _ ≤ ((1 + ‖a.1‖) ^ m * d) * (2 ^ m * (2 ^ m * sn m g / d * ((2 * π) ^ m * (1 + ‖a.2‖) ^ m))) :=
        mul_le_mul w (h.trans (mul_le_mul_of_nonneg_right t (by positivity))) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow (1 + ‖a.1‖) (1 + ‖a.2‖) m]; field_simp; ring

/-- The window moved to `y` and modulated by `ξ`. -/
def atom (g : 𝓢(V, ℂ)) (a : V × V) : 𝓢(V, ℂ) where
  toFun x := g (x - a.1) * wave a.2 x
  smooth' := (contDiff_shift g a.1).mul (contDiff_wave a.2)
  decay' k n := ⟨_, fun x => atom_aux g (max k n) a (le_max_left _ _) (le_max_right _ _) x⟩

theorem atom_apply (g : 𝓢(V, ℂ)) (a : V × V) (x : V) : atom g a x = g (x - a.1) * wave a.2 x := rfl

theorem atom_bound (g : 𝓢(V, ℂ)) (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a, sn m (atom g a) ≤ C * wt a ^ m := by
  have s0 := sn_nonneg m g
  exact ⟨2 ^ m * (2 ^ m * sn m g * (2 * π) ^ m), by positivity, fun a =>
    sn_le (mul_nonneg (by positivity) (pow_nonneg (wt_pos a).le _)) fun k hk n hn x => atom_aux g m a hk hn x⟩

theorem contDiff_atom_uncurried (g : 𝓢(V, ℂ)) : ContDiff ℝ ∞ fun z : (V × V) × V => g (z.2 - z.1.1) * wave z.1.2 z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : (V × V) × V => z.2 - z.1.1 := contDiff_snd.sub contDiff_fst.fst
  have h2 : ContDiff ℝ ∞ fun z : (V × V) × V => g (z.2 - z.1.1) := (g.smooth ⊤).comp h1
  have h3 : ContDiff ℝ ∞ fun z : (V × V) × V => z.1.2 := contDiff_fst.snd
  have h4 : ContDiff ℝ ∞ fun z : (V × V) × V => ⟪z.2, z.1.2⟫_ℝ := contDiff_snd.inner ℝ h3
  have h5 : ContDiff ℝ ∞ fun z : (V × V) × V => 2 * π * ⟪z.2, z.1.2⟫_ℝ := contDiff_const.mul h4
  have h6 : ContDiff ℝ ∞ fun z : (V × V) × V => ((2 * π * ⟪z.2, z.1.2⟫_ℝ : ℝ) : ℂ) := ofRealCLM.contDiff.comp h5
  exact h2.mul (h6.mul contDiff_const).cexp

theorem continuous_atom [FiniteDimensional ℝ V] (g : 𝓢(V, ℂ)) (hg : HasCompactSupport g) : Continuous (atom g) := by
  refine continuous_family _ (contDiff_atom_uncurried g) (atom g) (fun a x => rfl) fun a => ?_
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall (0 : V)
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  refine ⟨Metric.closedBall 0 (R + (‖a.1‖ + 1)), isCompact_closedBall _ _, ?_⟩
  have near : ∀ᶠ b : V × V in 𝓝 a, ‖b.1‖ < ‖a.1‖ + 1 :=
    (continuous_fst.norm.continuousAt (x := a)).eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [near] with b hb x hx
  have z : g (x - b.1) = 0 := by
    by_contra h
    have h1 := hR (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_closedBall_zero_iff, not_le] at hx
    have := norm_le_norm_add_norm_sub' x b.1
    linarith
  rw [atom_apply, z, zero_mul]

end SchwartzKernel
