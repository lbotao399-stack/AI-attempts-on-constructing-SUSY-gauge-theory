import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Strong differentiability of a Hilbert-valued word orbit from its
two-variable reflected Gram function. No spectrum, cone or gap is used. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace

namespace U11Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem strong_limit_of_gram {α : Type*} (l : Filter α) [l.NeBot]
    (D : α → H) (c : ℂ)
    (h : Tendsto (fun p : α × α => ⟪D p.1,D p.2⟫_ℂ) (l ×ˢ l) (𝓝 c)) :
    ∃ d : H, Tendsto D l (𝓝 d) := by
  have hd : Tendsto (fun x => ⟪D x,D x⟫_ℂ) l (𝓝 c) :=
    h.comp (tendsto_id.prodMk tendsto_id)
  have hl := Complex.continuous_re.continuousAt.tendsto.comp (hd.comp
      (tendsto_fst : Tendsto Prod.fst (l ×ˢ l) l))
  have hr := Complex.continuous_re.continuousAt.tendsto.comp (hd.comp
      (tendsto_snd : Tendsto Prod.snd (l ×ˢ l) l))
  have hm := Complex.continuous_re.continuousAt.tendsto.comp h
  have hsq : Tendsto (fun p : α × α => ‖D p.1 - D p.2‖^2) (l ×ˢ l) (𝓝 0) := by
    have hh := (hl.sub (hm.const_mul 2)).add hr
    have hz : c.re - 2*c.re + c.re = 0 := by ring
    rw [hz] at hh
    refine hh.congr' (Eventually.of_forall fun p => ?_)
    change (⟪D p.1,D p.1⟫_ℂ).re - 2*(⟪D p.1,D p.2⟫_ℂ).re +
      (⟪D p.2,D p.2⟫_ℂ).re = _
    have ha : (⟪D p.1,D p.1⟫_ℂ).re = ‖D p.1‖^2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (D p.1)
    have hb : (⟪D p.2,D p.2⟫_ℂ).re = ‖D p.2‖^2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (D p.2)
    rw [ha,hb]
    exact (norm_sub_sq (𝕜 := ℂ) (D p.1) (D p.2)).symm
  have hn : Tendsto (fun p : α × α => ‖D p.1 - D p.2‖) (l ×ˢ l) (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hh
  have hc : Cauchy (map D l) := by
    apply (IsUniformAddGroup.cauchy_map_iff_tendsto l D).2
    refine ⟨inferInstance, ?_⟩
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simpa only [sub_zero] using hn
  exact cauchy_map_iff_exists_tendsto.mp hc

def gram (F : ℝ → H) (s t : ℝ) : ℂ := ⟪F s,F t⟫_ℂ

def slope (F : ℝ → H) (t : ℝ) : H := t⁻¹ • (F t - F 0)

def mixedGram (G : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  (s : ℂ)⁻¹*(t : ℂ)⁻¹*(G s t - G s 0 - G 0 t + G 0 0)

omit [CompleteSpace H] in
theorem slope_gram (F : ℝ → H) (s t : ℝ) :
    ⟪slope F s,slope F t⟫_ℂ = mixedGram (gram F) s t := by
  unfold slope mixedGram gram
  rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul]
  simp only [Complex.real_smul, Complex.ofReal_inv, inner_sub_left, inner_sub_right]
  ring

theorem derivative_of_gram_limit (F : ℝ → H) (c : ℂ)
    (h : Tendsto (fun p : ℝ × ℝ => mixedGram (gram F) p.1 p.2)
      ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 c)) :
    ∃ d : H, HasDerivAt F d 0 := by
  have h' : Tendsto (fun p : ℝ × ℝ => ⟪slope F p.1,slope F p.2⟫_ℂ)
      ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 c) := by
    simpa only [slope_gram] using h
  obtain ⟨d,hd⟩ := strong_limit_of_gram (𝓝[≠] (0 : ℝ)) (slope F) c h'
  refine ⟨d,?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  change Tendsto (slope F) (𝓝[≠] (0 : ℝ)) (𝓝 d)
  exact hd

/-! A concrete mixed-derivative remainder. Two uses of the real
mean-value bound control the complex mixed difference; no complex
holomorphic derivative is taken. -/
theorem mixed_difference_bound (G A B : ℝ → ℝ → ℂ) (c : ℂ) (r e : ℝ)
    (hr : 0 ≤ r)
    (hA : ∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r,
      HasDerivAt (fun x => G x t) (A s t) s)
    (hB : ∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r,
      HasDerivAt (A s) (B s t) t)
    (hb : ∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r, ‖B s t - c‖ ≤ e)
    (s t : ℝ) (hs : s ∈ Icc (-r) r) (ht : t ∈ Icc (-r) r) :
    ‖G s t - G s 0 - G 0 t + G 0 0 - (s*t) • c‖ ≤ e*|s| *|t| := by
  have hz : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr⟩
  have first (u : ℝ) (hu : u ∈ Icc (-r) r) :
      ‖A u t - A u 0 - t • c‖ ≤ e*|t| := by
    have hder (x : ℝ) (hx : x ∈ Icc (-r) r) :
        HasDerivWithinAt (fun y : ℝ => A u y - y • c) (B u x - c) (Icc (-r) r) x :=
      ((hB u hu x hx).sub (by simpa using (hasDerivAt_id' x).smul_const c)).hasDerivWithinAt
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun x hx => hb u hu x hx) (convex_Icc (-r) r) hz ht
    have heq : A u t - A u 0 - t • c =
        (A u t - t • c) - (A u 0 - (0:ℝ) • c) := by
      simp only [zero_smul, sub_zero]
      abel
    rw [heq]
    simpa only [sub_zero, Real.norm_eq_abs] using hh
  have hder (x : ℝ) (hx : x ∈ Icc (-r) r) :
      HasDerivWithinAt (fun y : ℝ => G y t - G y 0 - y • (t • c))
        (A x t - A x 0 - t • c) (Icc (-r) r) x :=
    (((hA x hx t ht).sub (hA x hx 0 hz)).sub
      (by simpa using (hasDerivAt_id' x).smul_const (t • c))).hasDerivWithinAt
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun x hx => first x hx) (convex_Icc (-r) r) hz hs
  have heq : G s t - G s 0 - G 0 t + G 0 0 - (s*t) • c =
      (G s t - G s 0 - s • (t • c)) - (G 0 t - G 0 0 - (0:ℝ) • (t • c)) := by
    simp only [smul_smul, zero_mul, zero_smul, sub_zero]
    abel
  rw [heq]
  simpa only [sub_zero, Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using hh

theorem mixed_quotient_bound (G : ℝ → ℝ → ℂ) (c : ℂ)
    (s t e : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (hb : ‖G s t - G s 0 - G 0 t + G 0 0 - (s*t) • c‖ ≤ e*|s| *|t|) :
    ‖mixedGram G s t - c‖ ≤ e := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have he : mixedGram G s t - c = (s : ℂ)⁻¹*(t : ℂ)⁻¹*
      (G s t - G s 0 - G 0 t + G 0 0 - (s*t) • c) := by
    simp only [mixedGram, Complex.real_smul, Complex.ofReal_mul]
    field_simp
  rw [he, norm_mul, norm_mul, norm_inv, norm_inv,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ |s|⁻¹*|t|⁻¹*(e*|s| *|t|) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = e := by field_simp [abs_ne_zero.mpr hs, abs_ne_zero.mpr ht]

theorem derivative_of_local_mixed_gram (F : ℝ → H) (A B : ℝ → ℝ → ℂ) (c : ℂ)
    (hlocal : ∀ e > 0, ∃ r > 0,
      (∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r,
         HasDerivAt (fun x => gram F x t) (A s t) s) ∧
      (∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r,
         HasDerivAt (A s) (B s t) t) ∧
      (∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r, ‖B s t - c‖ ≤ e)) :
    ∃ d : H, HasDerivAt F d 0 := by
  apply derivative_of_gram_limit F c
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨r,hr,hA,hB,hb⟩ := hlocal (e/2) (by positivity)
  let l := 𝓝[≠] (0 : ℝ)
  have hnear : ∀ᶠ x in l, x ∈ Icc (-r) r := by
    have hball : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Metric.ball (0 : ℝ) r :=
      Metric.ball_mem_nhds _ hr
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds] with x hx
    have hnorm : |x| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    exact abs_le.mp hnorm.le
  have hnz : ∀ᶠ x in l, x ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hnear.prod_inl l,hnear.prod_inr l,hnz.prod_inl l,hnz.prod_inr l]
    with p hs ht hsn htn
  rw [dist_eq_norm]
  exact (mixed_quotient_bound (gram F) c p.1 p.2 (e/2) hsn htn
    (mixed_difference_bound (gram F) A B c r (e/2) hr.le hA hB hb p.1 p.2 hs ht)).trans_lt (by linarith)

#print axioms U11Gram.strong_limit_of_gram
#print axioms U11Gram.slope_gram
#print axioms U11Gram.derivative_of_gram_limit
#print axioms U11Gram.mixed_difference_bound
#print axioms U11Gram.mixed_quotient_bound
#print axioms U11Gram.derivative_of_local_mixed_gram
end U11Gram
