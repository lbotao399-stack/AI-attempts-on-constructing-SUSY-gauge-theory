import RealFlux.Uniform

/-! # The smeared commutator

`f` is a charge density that is `η(t)` inside a ball and `g` is a test function in a small double cone. The commutator of the two, with the
regulator `e`, converges to `∫ g` times the limit of the jump. -/

noncomputable section

open scoped Topology ContDiff
open MeasureTheory Filter Set Function Complex

namespace RealFlux

variable {γ : Fin 4 → Pt → ℂ} {wp wm : ℂ → X3 → ℂ} {E : Fin 3 → ℂ → X3 → ℂ}

/-- The charge density: `η` in time inside the ball of radius `r`, and nothing at times beyond `τ`. -/
structure Profile (f : Pt → ℂ) (η : ℝ → ℂ) (τ r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inner : ∀ t x, r3 x ≤ r → f (t, x) = η t
  off : ∀ t x, τ < |t| → f (t, x) = 0
  one : ∫ t, η t = 1

/-- The regulated commutator before smearing. -/
def two (wp wm : ℂ → X3 → ℂ) (e : ℝ) (p : Pt) : ℂ := wp (p.1 + e * I) p.2 - wm (p.1 - e * I) p.2

theorem two_continuous (h : Sides γ wp wm E) {e : ℝ} (he : 0 < e) : Continuous (two wp wm e) := by
  refine Continuous.sub ?_ ?_
  · exact h.wp_cont.comp_continuous (f := fun p : Pt => ((p.1 + e * I : ℂ), p.2)) (by fun_prop) fun p => by simpa using he
  · exact h.wm_cont.comp_continuous (f := fun p : Pt => ((p.1 - e * I : ℂ), p.2)) (by fun_prop) fun p => by simpa using he

theorem smear_integrable {W : Pt → ℂ} (hW : Continuous W) {f g : Pt → ℂ} (cf : Continuous f) (sf : HasCompactSupport f)
    (cg : Continuous g) (sg : HasCompactSupport g) : Integrable fun z : Pt × Pt => g z.1 * (f (z.2 + z.1) * W z.2) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (cg.comp continuous_fst).mul ((cf.comp (continuous_snd.add continuous_fst)).mul (hW.comp continuous_snd))
  · refine HasCompactSupport.intro (K := (fun z : Pt × Pt => (z.1, z.2 - z.1)) '' (tsupport g ×ˢ tsupport f))
      ((sg.isCompact.prod sf.isCompact).image (by fun_prop)) fun z hz => ?_
    by_contra n
    have n1 : g z.1 ≠ 0 := left_ne_zero_of_mul n
    have n2 : f (z.2 + z.1) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul n)
    exact hz ⟨(z.1, z.2 + z.1), ⟨subset_tsupport _ n1, subset_tsupport _ n2⟩, by simp⟩

theorem smeared_limit (hγ : Current γ) (h : Sides γ wp wm E) {f g : Pt → ℂ} {η : ℝ → ℂ} {ρ τ r : ℝ} (hf : Profile f η τ r)
    (cg : Continuous g) (sg : HasCompactSupport g) (hg : ∀ p, g p ≠ 0 → |p.1| + r3 p.2 < ρ) (hr : 2 * ρ + τ < r) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    {χ : X3 → ℂ} (cχ : ContDiff ℝ ∞ χ) (sχ : HasCompactSupport χ) (χ1 : ∀ x, ‖χ x‖ ≤ 1) (χin : ∀ x, r3 x ≤ r - ρ → χ x = 1)
    {L : ℂ} (hL : Tendsto (jump γ χ) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun e : ℝ => ∫ q, g q * ∫ p, f (p + q) * two wp wm e p) (𝓝[>] 0) (𝓝 ((∫ q, g q) * L)) := by
  -- a compact set that contains the supports of all translated cutoff functions
  let S : Set X3 := (fun z : Pt × Pt => z.1.2 - z.2.2) '' (tsupport f ×ˢ tsupport g) ∪ tsupport χ
  have hS : IsCompact S := ((hf.compact.isCompact.prod sg.isCompact).image (by fun_prop)).union sχ
  have R0 : 0 < r - ρ := by linarith
  have TR : τ + ρ < r - ρ := by linarith
  have cutχ : Cut S (r - ρ) χ 1 := ⟨cχ, fun x hx => image_eq_zero_of_nmem_tsupport fun q => hx (Or.inr q), χin⟩
  obtain ⟨M1, hM1⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  have df : ∀ k, HasCompactSupport fun p => fderiv ℝ f p (ek k) := fun k => hf.compact.fderiv_apply ℝ _
  have cdf : ∀ v, Continuous fun p => fderiv ℝ f p v := fun v => (hf.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  choose M2 hM2 using fun k => (df k).exists_bound_of_continuous (cdf (ek k))
  set M := max M1 (∑ k, |M2 k|) with hM
  have M0 : 0 ≤ M := ((norm_nonneg _).trans (hM1 0)).trans (le_max_left _ _)
  have ηf : ∀ t, η t = f (t, 0) := fun t => (hf.inner t 0 (by rw [r3_zero]; linarith)).symm
  have cη : Continuous η := by rw [funext ηf]; exact hf.smooth.continuous.comp (by fun_prop)
  have η0 : ∀ t, τ < |t| → η t = 0 := fun t ht => by rw [ηf]; exact hf.off t 0 ht
  have iη : Integrable η := cη.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -τ) (b := τ)) fun t ht =>
    η0 t (by by_contra q; exact ht (abs_le.1 (not_lt.1 q))))
  have cut : ∀ q ∈ tsupport g, |q.1| + r3 q.2 ≤ ρ → ∀ t, Cut S (r - ρ) (fun x => f ((t, x) + q)) (η (t + q.1)) := fun q hq q1 t => by
    refine ⟨hf.smooth.comp ((contDiff_prodMk_right t).add contDiff_const), fun x hx => ?_, fun x hx => ?_⟩
    · exact image_eq_zero_of_nmem_tsupport fun q' => hx (Or.inl ⟨((t, x) + q, q), ⟨q', hq⟩, by simp⟩)
    · exact hf.inner _ _ ((r3_add _ _).trans (by have := abs_nonneg q.1; linarith))
  have dsl : ∀ (q : Pt) (t : ℝ) (x : X3) k, fderiv ℝ (fun x => f ((t, x) + q)) x (Pi.single k 1) = fderiv ℝ f ((t, x) + q) (ek k) := fun q t x k => by
    have a : HasFDerivAt f (fderiv ℝ f ((t, x) + q)) ((t, x) + q) := (hf.smooth.differentiable (by simp) _).hasFDerivAt
    have b : HasFDerivAt (fun x : X3 => ((t, x) : Pt) + q) (ContinuousLinearMap.inr ℝ ℝ X3) x := (hasFDerivAt_prodMk_right t x).add_const q
    have := (a.comp x b).fderiv
    rw [show (f ∘ fun x : X3 => ((t, x) : Pt) + q) = fun x => f ((t, x) + q) from rfl] at this
    rw [this]; simp [ek]
  have hg' : ∀ q ∈ tsupport g, |q.1| + r3 q.2 ≤ ρ := fun q hq =>
    closure_minimal (s := support g) (t := {p : Pt | |p.1| + r3 p.2 ≤ ρ}) (fun p hp => (hg p hp).le)
      (isClosed_le ((continuous_fst.abs).add (r3_continuous.comp continuous_snd)) continuous_const) hq
  -- the estimate for one point `q` of the support of `g`
  have point : ∀ θ > 0, ∃ e₀ > 0, ∀ e : ℝ, 0 < e → e < e₀ → ∀ q, g q ≠ 0 →
      ‖(∫ p, f (p + q) * two wp wm e p) - jump γ χ e‖ ≤ θ := fun θ θ0 => by
    obtain ⟨e₀, e₀p, H⟩ := comm_bound hγ h hS R0 TR cutχ χ1 (η := θ / (M * (2 * (τ + ρ)) + 1)) (by positivity)
    refine ⟨e₀, e₀p, fun e e0 he q gq => ?_⟩
    have qs : q ∈ tsupport g := subset_tsupport _ gq
    have q1 := hg' q qs
    have ii : Integrable fun p : Pt => f (p + q) * two wp wm e p := by
      refine ((hf.smooth.continuous.comp (continuous_add_right q)).mul (two_continuous h e0)).integrable_of_hasCompactSupport ?_
      exact (hf.compact.comp_homeomorph (Homeomorph.addRight q)).mul_right
    have slice : ∀ t : ℝ, ∫ x, f ((t, x) + q) * two wp wm e (t, x) = comm wp wm (fun x => f ((t, x) + q)) e t := fun t => by
      have cs := cut q qs q1 t
      have ck : HasCompactSupport fun x => f ((t, x) + q) := HasCompactSupport.intro hS cs.off
      have c1 : Continuous fun x => wp (t + e * I) x :=
        h.wp_cont.comp_continuous (f := fun x : X3 => ((t + e * I : ℂ), x)) (by fun_prop) fun p => by simpa using e0
      have c2 : Continuous fun x => wm (t - e * I) x :=
        h.wm_cont.comp_continuous (f := fun x : X3 => ((t - e * I : ℂ), x)) (by fun_prop) fun p => by simpa using e0
      unfold comm
      rw [← integral_sub ((c1.mul cs.smooth.continuous).integrable_of_hasCompactSupport ck.mul_left)
        ((c2.mul cs.smooth.continuous).integrable_of_hasCompactSupport ck.mul_left)]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [two]; ring)
    have fub : ∫ p, f (p + q) * two wp wm e p = ∫ t, comm wp wm (fun x => f ((t, x) + q)) e t := by
      rw [show (volume : Measure Pt) = (volume : Measure ℝ).prod (volume : Measure X3) from rfl, integral_prod _ ii]
      exact integral_congr_ae (Eventually.of_forall slice)
    have i1 : Integrable fun t => comm wp wm (fun x => f ((t, x) + q)) e t := ii.integral_prod_left.congr (Eventually.of_forall slice)
    have i2 : Integrable fun t => η (t + q.1) := iη.comp_add_right q.1
    have o1 : ∫ t, η (t + q.1) = 1 := by rw [integral_add_right_eq_self (fun t => η t)]; exact hf.one
    have diff : (∫ t, comm wp wm (fun x => f ((t, x) + q)) e t) - jump γ χ e =
        ∫ t in Icc (-(τ + ρ)) (τ + ρ), (comm wp wm (fun x => f ((t, x) + q)) e t - η (t + q.1) * jump γ χ e) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub i1 (i2.mul_const _), integral_mul_const, o1, one_mul]
      intro t ht
      have t1 : τ + ρ < |t| := by by_contra n; exact ht (abs_le.1 (not_lt.1 n))
      have t2 : τ < |t + q.1| := by
        have := abs_sub_abs_le_abs_sub t (-q.1)
        rw [sub_neg_eq_add, abs_neg] at this
        have := r3_nonneg q.2
        linarith
      have z : (fun x => f ((t, x) + q)) = fun _ => 0 := funext fun x => hf.off _ _ t2
      rw [η0 _ t2, z]; simp [comm]
    rw [fub, diff]
    have vol : (volume : Measure ℝ).real (Icc (-(τ + ρ)) (τ + ρ)) = 2 * (τ + ρ) := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    refine (norm_setIntegral_le_of_norm_le_const (C := M * (θ / (M * (2 * (τ + ρ)) + 1))) measure_Icc_lt_top fun t ht => ?_).trans ?_
    · refine H e e0 he _ _ M (cut q qs q1 t) (fun x => (hM1 _).trans (le_max_left _ _)) (fun x k => ?_) t (abs_le.2 ht)
      rw [dsl]
      exact (((hM2 k _).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun k => |M2 k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))).trans
        (le_max_right _ _)
    · rw [vol, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  have ig : Integrable g := cg.integrable_of_hasCompactSupport sg
  have err : Tendsto (fun e : ℝ => (∫ q, g q * ∫ p, f (p + q) * two wp wm e p) - (∫ q, g q) * jump γ χ e) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε ε0
    set N := ∫ q, ‖g q‖ with hN
    have N0 : 0 ≤ N := integral_nonneg fun q => norm_nonneg _
    obtain ⟨e₀, e₀p, H⟩ := point (ε / (2 * (N + 1))) (by positivity)
    refine ⟨e₀, e₀p, fun {e} he hd => ?_⟩
    have e0 : 0 < e := he
    have he' : e < e₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos e0] at hd
    have ii : Integrable fun q => g q * ∫ p, f (p + q) * two wp wm e p := by
      have := (smear_integrable (two_continuous h e0) hf.smooth.continuous hf.compact cg sg).integral_prod_left
      exact this.congr (Eventually.of_forall fun q => by simp only [integral_const_mul])
    rw [dist_zero_right, ← integral_mul_const, ← integral_sub ii (ig.mul_const _)]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (g := fun q => ‖g q‖ * (ε / (2 * (N + 1)))) (ig.norm.mul_const _)
      (Eventually.of_forall fun q => ?_)) ?_
    · rw [← mul_sub, norm_mul]
      by_cases gq : g q = 0
      · simp [gq]
      · exact mul_le_mul_of_nonneg_left (H e e0 he' q gq) (norm_nonneg _)
    · rw [integral_mul_const, ← hN, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  have := err.add (hL.const_mul (∫ q, g q))
  rw [zero_add] at this
  exact this.congr fun e => by ring

end RealFlux
