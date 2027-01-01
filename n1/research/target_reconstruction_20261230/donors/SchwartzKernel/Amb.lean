import SchwartzKernel.Atom

/-! # The short-time Fourier transform decays

`cut g y f x = f x * g (x - y)` and `amb g f (y, ξ) = 𝓕 (cut g y f) ξ`. `amb_bound`: every power of the weight times `amb g f` is bounded by
a seminorm of `f`. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology FourierTransform InnerProductSpace Real

open MeasureTheory Filter Complex

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem cut_aux (g f : 𝓢(V, ℂ)) (y : V) (m M : ℕ) {k n : ℕ} (hk : k ≤ m) (hn : n ≤ m) (x : V) :
    (1 + ‖y‖) ^ M * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => f x * g (x - y)) x‖) ≤
      2 ^ m * (2 ^ (m + M) * 2 ^ (m + M) * sn (m + M) g) * sn (m + M) f := by
  set d := (1 + ‖x‖) ^ (m + M) with hd
  set e := (1 + ‖x - y‖) ^ (m + M) with he
  have d0 : 0 < d := by positivity
  have e0 : 0 < e := by positivity
  have sf := sn_nonneg (m + M) f
  have sg := sn_nonneg (m + M) g
  have h := product_bound (f.smooth ⊤) (contDiff_shift g y) x (n := n) (P := 2 ^ (m + M) * sn (m + M) f / d)
    (Q := 2 ^ (m + M) * sn (m + M) g / e)
    (fun i hi => by rw [le_div_iff₀ d0, mul_comm]; exact pow_le_sn le_rfl (hi.trans (hn.trans (Nat.le_add_right _ _))) f x)
    (fun i hi => by rw [le_div_iff₀ e0, mul_comm]; exact shift_bound g (hi.trans (hn.trans (Nat.le_add_right _ _))) x y)
  have x1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have z1 : 1 ≤ 1 + ‖x - y‖ := by linarith [norm_nonneg (x - y)]
  have w : (1 + ‖y‖) ^ M * ‖x‖ ^ k ≤ d * e := by
    calc (1 + ‖y‖) ^ M * ‖x‖ ^ k ≤ ((1 + ‖x‖) * (1 + ‖x - y‖)) ^ M * (1 + ‖x‖) ^ m :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (one_add_split' x y) _)
            ((pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans (pow_le_pow_right₀ x1 hk)) (by positivity) (by positivity)
      _ = d * (1 + ‖x - y‖) ^ M := by rw [hd, mul_pow, pow_add]; ring
      _ ≤ d * e := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z1 (Nat.le_add_left _ _)) d0.le
  have t : (2 : ℝ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hn
  rw [← mul_assoc]
  calc _ ≤ (d * e) * (2 ^ m * (2 ^ (m + M) * sn (m + M) f / d * (2 ^ (m + M) * sn (m + M) g / e))) :=
        mul_le_mul w (h.trans (mul_le_mul_of_nonneg_right t (by positivity))) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- The product with a window at `y`. -/
def cut (g : 𝓢(V, ℂ)) (y : V) (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) where
  toFun x := f x * g (x - y)
  smooth' := (f.smooth ⊤).mul (contDiff_shift g y)
  decay' k n := ⟨_, fun x => by simpa using cut_aux g f y (max k n) 0 (le_max_left _ _) (le_max_right _ _) x⟩

theorem cut_apply (g : 𝓢(V, ℂ)) (y : V) (f : 𝓢(V, ℂ)) (x : V) : cut g y f x = f x * g (x - y) := rfl

theorem cut_bound (g : 𝓢(V, ℂ)) (m M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f y, (1 + ‖y‖) ^ M * sn m (cut g y f) ≤ C * sn (m + M) f := by
  have sg := sn_nonneg (m + M) g
  refine ⟨2 ^ m * (2 ^ (m + M) * 2 ^ (m + M) * sn (m + M) g), by positivity, fun f y => ?_⟩
  have p : 0 < (1 + ‖y‖) ^ M := by positivity
  rw [← le_div_iff₀' p]
  refine sn_le (div_nonneg (mul_nonneg (by positivity) (sn_nonneg _ _)) p.le) fun k hk n hn x => ?_
  rw [le_div_iff₀' p]
  exact cut_aux g f y m M hk hn x

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The short-time Fourier transform. -/
def amb (g f : 𝓢(V, ℂ)) (a : V × V) : ℂ := 𝓕 (cut g a.1 f) a.2

theorem amb_eq (g f : 𝓢(V, ℂ)) (a : V × V) : amb g f a = ∫ x, f x * g (x - a.1) * wave (-a.2) x := by
  unfold amb
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cut_apply, smul_eq_mul, wave, inner_neg_right]
  rw [mul_comm]; congr 3; push_cast; ring

theorem amb_bound (g : 𝓢(V, ℂ)) (M : ℕ) : ∃ C m, 0 ≤ C ∧ ∀ f a, wt a ^ M * ‖amb g f a‖ ≤ C * sn m f := by
  let F : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) := FourierTransform.fourierCLM ℂ 𝓢(V, ℂ)
  obtain ⟨C₁, m, h1, hF⟩ := exists_sn ((sn M).comp F.toLinearMap) ((continuous_sn M).comp F.continuous)
  obtain ⟨C₂, h2, hc⟩ := cut_bound g m M
  refine ⟨2 ^ M * (C₁ * C₂), m + M, by positivity, fun f a => ?_⟩
  have e1 : (1 + ‖a.2‖) ^ M * ‖amb g f a‖ ≤ 2 ^ M * sn M (F (cut g a.1 f)) := by
    have := pow_le_sn (m := M) le_rfl (Nat.zero_le M) (F (cut g a.1 f)) a.2
    rwa [norm_iteratedFDeriv_zero] at this
  have e2 : sn M (F (cut g a.1 f)) ≤ C₁ * sn m (cut g a.1 f) := hF _
  calc wt a ^ M * ‖amb g f a‖ = (1 + ‖a.1‖) ^ M * ((1 + ‖a.2‖) ^ M * ‖amb g f a‖) := by rw [wt, mul_pow]; ring
    _ ≤ (1 + ‖a.1‖) ^ M * (2 ^ M * (C₁ * sn m (cut g a.1 f))) :=
        mul_le_mul_of_nonneg_left (e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) (by positivity)
    _ = 2 ^ M * C₁ * ((1 + ‖a.1‖) ^ M * sn m (cut g a.1 f)) := by ring
    _ ≤ 2 ^ M * C₁ * (C₂ * sn (m + M) f) := mul_le_mul_of_nonneg_left (hc f a.1) (by positivity)
    _ = _ := by ring

theorem amb_add (g f h : 𝓢(V, ℂ)) (a : V × V) : amb g (f + h) a = amb g f a + amb g h a := by
  have e : cut g a.1 (f + h) = cut g a.1 f + cut g a.1 h := by ext x; simp [cut_apply, add_mul]
  have := congrArg (fun u : 𝓢(V, ℂ) => u a.2) (map_add (FourierTransform.fourierCLM ℂ 𝓢(V, ℂ)) (cut g a.1 f) (cut g a.1 h))
  unfold amb; rw [e]; exact this

theorem amb_smul (g f : 𝓢(V, ℂ)) (c : ℂ) (a : V × V) : amb g (c • f) a = c * amb g f a := by
  have e : cut g a.1 (c • f) = c • cut g a.1 f := by ext x; simp [cut_apply, mul_assoc]
  have := congrArg (fun u : 𝓢(V, ℂ) => u a.2) (map_smul (FourierTransform.fourierCLM ℂ 𝓢(V, ℂ)) c (cut g a.1 f))
  unfold amb; rw [e]; exact this

theorem continuous_amb (g f : 𝓢(V, ℂ)) : Continuous (amb g f) := by
  have e : amb g f = fun a => ∫ x, f x * g (x - a.1) * wave (-a.2) x := funext (amb_eq g f)
  rw [e]
  refine continuous_of_dominated (bound := fun x => ‖f x‖ * sn 0 g) (fun a => ?_) (fun a => ?_) (f.integrable.norm.mul_const _) ?_
  · exact ((f.continuous.mul (g.continuous.comp (continuous_id.sub continuous_const))).mul
      (contDiff_wave _).continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_mul, norm_wave, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_sn 0 g _) (norm_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    have i : Continuous fun a : V × V => ⟪x, -a.2⟫_ℝ := continuous_const.inner continuous_snd.neg
    have w : Continuous fun a : V × V => wave (-a.2) x :=
      ((continuous_ofReal.comp (continuous_const.mul i)).mul continuous_const).cexp
    exact (continuous_const.mul (g.continuous.comp (continuous_const.sub continuous_fst))).mul w

end SchwartzKernel
