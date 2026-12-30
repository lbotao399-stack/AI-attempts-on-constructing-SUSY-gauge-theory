import RealFlux.Holo

/-! # The jump of the charge at the time of the field

`v` is the time of the current and `ζ` the time of the field. `Fm` is the charge before the field and `Fp` the charge after it. Both have the derivative `E`
in `v`, and `E` is continuous across the line `Im v = Im ζ`, as long as the distance of the real parts is less than `R`. So the difference `Fm - Fp` near this
line has a limit. The limit does not depend on the real distance, is holomorphic in `ζ`, and is known when it is known on the imaginary axis. -/

noncomputable section

open scoped Topology
open MeasureTheory Filter Set Function Complex

namespace WardReal
open RealFlux

/-! ## The derivative is known on the axis -/

/-- An interval integral of holomorphic functions. -/
theorem holo_interval {U : Set ℂ} (hU : IsOpen U) {a b : ℝ} {Φ : ℂ → ℝ → ℂ} (hc : ContinuousOn (uncurry Φ) (U ×ˢ uIcc a b))
    (hd : ∀ x ∈ uIcc a b, DifferentiableOn ℂ (fun z => Φ z x) U) : DifferentiableOn ℂ (fun z => ∫ x in a..b, Φ z x) U := by
  have h := holo_integral hU (isCompact_uIcc (a := a) (b := b)) volume hc hd
  have e (z : ℂ) : ∫ x in a..b, Φ z x = (if a ≤ b then 1 else -1 : ℝ) • ∫ x in uIcc a b, Φ z x := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, uIoc, uIcc, setIntegral_congr_set Ioc_ae_eq_Icc]
  simp only [e]
  exact h.const_smul _

/-- `F` has the derivative `H` in the first variable for all values of the second one, if this is true on the imaginary axis. The domain is a condition on the
imaginary parts. -/
theorem deriv_of_axis {B : Set (ℝ × ℝ)} (oB : IsOpen B) (cB : Convex ℝ B) {F H : ℂ → ℂ → ℂ}
    (F1 : ∀ ζ : ℂ, DifferentiableOn ℂ (fun v => F v ζ) {v | (v.im, ζ.im) ∈ B}) (F2 : ∀ v : ℂ, DifferentiableOn ℂ (F v) {ζ | (v.im, ζ.im) ∈ B})
    (H1 : ∀ ζ : ℂ, DifferentiableOn ℂ (fun v => H v ζ) {v | (v.im, ζ.im) ∈ B}) (H2 : ∀ v : ℂ, DifferentiableOn ℂ (H v) {ζ | (v.im, ζ.im) ∈ B})
    (Hc : ContinuousOn (uncurry H) {p | (p.1.im, p.2.im) ∈ B})
    (ax : ∀ τ σ : ℝ, (τ, σ) ∈ B → HasDerivAt (fun τ : ℝ => F (τ * I) (σ * I)) (I * H (τ * I) (σ * I)) τ) {v ζ : ℂ} (h : (v.im, ζ.im) ∈ B) :
    HasDerivAt (fun v => F v ζ) (H v ζ) v := by
  have im (τ : ℝ) : (τ * I : ℂ).im = τ := by simp
  have line (τ : ℝ) : HasDerivAt (fun τ : ℝ => (τ * I : ℂ)) I τ := by simpa using (hasDerivAt_id τ).ofReal_comp.mul_const I
  -- the vertical direction, for all `ζ`
  have vert (τ₀ : ℝ) (h0 : (τ₀, ζ.im) ∈ B) : HasDerivAt (fun τ : ℝ => F (τ * I) ζ) (I * H (τ₀ * I) ζ) τ₀ := by
    have c0 : ContinuousAt (fun τ : ℝ => ((τ, ζ.im) : ℝ × ℝ)) τ₀ := by fun_prop
    have ev : ∀ᶠ τ in 𝓝 τ₀, (τ, ζ.im) ∈ B := c0.eventually_mem (oB.mem_nhds h0)
    have eq : ∀ᶠ τ : ℝ in 𝓝 τ₀, F (τ * I) ζ = F (τ₀ * I) ζ + ∫ θ in τ₀..τ, I * H (θ * I) ζ := by
      filter_upwards [ev] with τ hτ
      let U : Set ℂ := {z | (τ₀, z.im) ∈ B} ∩ {z | (τ, z.im) ∈ B}
      have pre (t : ℝ) : IsOpen {z : ℂ | (t, z.im) ∈ B} := oB.preimage (by fun_prop : Continuous fun z : ℂ => ((t, z.im) : ℝ × ℝ))
      have cpre (t : ℝ) : Convex ℝ {z : ℂ | (t, z.im) ∈ B} := fun x hx y hy a b ha hb hab => by
        have := cB hx hy ha hb hab
        have e : a • ((t, x.im) : ℝ × ℝ) + b • ((t, y.im) : ℝ × ℝ) = (t, (a • x + b • y).im) := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [← add_mul, hab, one_mul]
          · simp
        rwa [e] at this
      have seg (z : ℂ) (hz : z ∈ U) (θ : ℝ) (hθ : θ ∈ uIcc τ₀ τ) : (θ, z.im) ∈ B := by
        rw [← segment_eq_uIcc] at hθ
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hθ
        have := cB hz.1 hz.2 ha hb hab
        have e : a • ((τ₀, z.im) : ℝ × ℝ) + b • ((τ, z.im) : ℝ × ℝ) = (a • τ₀ + b • τ, z.im) := by
          ext
          · simp
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [← add_mul, hab, one_mul]
        rwa [e] at this
      have hh : DifferentiableOn ℂ (fun z => ∫ θ in τ₀..τ, I * H (θ * I) z) U := by
        refine holo_interval ((pre _).inter (pre _)) (Φ := fun z θ => I * H (θ * I) z) ?_ fun θ hθ => ?_
        · refine continuousOn_const.mul (Hc.comp (f := fun p : ℂ × ℝ => ((p.2 * I : ℂ), p.1)) (by fun_prop) fun p hp => ?_)
          simpa using seg p.1 hp.1 p.2 hp.2
        · exact ((H2 (θ * I)).mono fun z hz => by simpa using seg z hz θ hθ).const_mul I
      have g1 : DifferentiableOn ℂ (F (τ * I)) U := (F2 (τ * I)).mono fun z hz => by simpa using hz.2
      have g2 : DifferentiableOn ℂ (F (τ₀ * I)) U := (F2 (τ₀ * I)).mono fun z hz => by simpa using hz.1
      have mem : (ζ.im * I : ℂ) ∈ U := ⟨by simpa using h0, by simpa using hτ⟩
      refine eq_of_axis ((pre _).inter (pre _)) ((cpre _).inter (cpre _)).isPreconnected g1 (g2.add hh) (s₀ := ζ.im) mem ?_ (show ζ ∈ U from ⟨h0, hτ⟩)
      have ev2 : ∀ᶠ s : ℝ in 𝓝 ζ.im, (s * I : ℂ) ∈ U :=
        (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ => (s * I : ℂ))).eventually_mem (((pre _).inter (pre _)).mem_nhds mem)
      filter_upwards [ev2] with s hs
      have sg (θ : ℝ) (hθ : θ ∈ uIcc τ₀ τ) : (θ, s) ∈ B := by simpa using seg _ hs θ hθ
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := τ₀) (b := τ) (f := fun θ : ℝ => F (θ * I) (s * I)) (f' := fun θ => I * H (θ * I) (s * I))
        (fun θ hθ => ax θ s (sg θ hθ)) (by
          refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (Hc.comp (f := fun θ : ℝ => ((θ * I : ℂ), (s * I : ℂ))) (by fun_prop) fun θ hθ => ?_))
          simpa using sg θ hθ)
      simp only [this, add_sub_cancel]
    have d : HasDerivAt (fun τ : ℝ => ∫ θ in τ₀..τ, I * H (θ * I) ζ) (I * H (τ₀ * I) ζ) τ₀ := by
      have oI : IsOpen {θ : ℝ | (θ, ζ.im) ∈ B} := oB.preimage (by fun_prop : Continuous fun θ : ℝ => ((θ, ζ.im) : ℝ × ℝ))
      have cI : ContinuousOn (fun θ : ℝ => I * H (θ * I) ζ) {θ | (θ, ζ.im) ∈ B} :=
        continuousOn_const.mul (Hc.comp (f := fun θ : ℝ => ((θ * I : ℂ), ζ)) (by fun_prop) fun θ hθ => by simpa using hθ)
      exact intervalIntegral.integral_hasDerivAt_right (by simp) (cI.stronglyMeasurableAtFilter oI _ h0) (cI.continuousAt (oI.mem_nhds h0))
    simpa using (d.const_add (F (τ₀ * I) ζ)).congr_of_eventuallyEq eq
  -- all directions
  let U : Set ℂ := {v | (v.im, ζ.im) ∈ B}
  have oU : IsOpen U := oB.preimage (by fun_prop : Continuous fun v : ℂ => ((v.im, ζ.im) : ℝ × ℝ))
  have cU : Convex ℝ U := fun x hx y hy a b ha hb hab => by
    have := cB hx hy ha hb hab
    have e : a • ((x.im, ζ.im) : ℝ × ℝ) + b • ((y.im, ζ.im) : ℝ × ℝ) = ((a • x + b • y).im, ζ.im) := by
      ext
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [← add_mul, hab, one_mul]
    rwa [e] at this
  have eq : EqOn (deriv fun v => F v ζ) (fun v => H v ζ) U := by
    have mem : (v.im * I : ℂ) ∈ U := by simpa [U] using h
    refine eq_of_axis oU cU.isPreconnected ((F1 ζ).deriv oU) (H1 ζ) (s₀ := v.im) mem ?_
    have ev : ∀ᶠ s : ℝ in 𝓝 v.im, (s * I : ℂ) ∈ U :=
      (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ => (s * I : ℂ))).eventually_mem (oU.mem_nhds mem)
    filter_upwards [ev] with s hs
    have a := (((F1 ζ).differentiableAt (oU.mem_nhds hs)).hasDerivAt.scomp s (line s))
    have b := a.unique (vert s (by simpa [U] using hs))
    rw [smul_eq_mul] at b
    exact mul_left_cancel₀ I_ne_zero b
  have a := ((F1 ζ).differentiableAt (oU.mem_nhds h)).hasDerivAt
  rwa [eq h] at a

/-! ## The jump -/

/-- What the two charges and the flux through the sides satisfy, for all times in the strip `|Im| < K`. -/
structure Charge (K R : ℝ) (Fm Fp E : ℂ → ℂ → ℂ) (D : ℂ → ℂ) : Prop where
  side : ContinuousOn (uncurry E) {p | |p.1.im| < K ∧ |p.2.im| < K ∧ |p.1.re - p.2.re| < R}
  before : ∀ v ζ : ℂ, -K < v.im → v.im < ζ.im → ζ.im < K → |v.re - ζ.re| < R → HasDerivAt (fun v => Fm v ζ) (E v ζ) v
  after : ∀ v ζ : ℂ, -K < ζ.im → ζ.im < v.im → v.im < K → |v.re - ζ.re| < R → HasDerivAt (fun v => Fp v ζ) (E v ζ) v
  holo_before : ∀ ε : ℝ, 0 < ε → DifferentiableOn ℂ (fun ζ => Fm (ζ - ε * I) ζ) {ζ | -K < ζ.im - ε ∧ ζ.im < K}
  holo_after : ∀ ε : ℝ, 0 < ε → DifferentiableOn ℂ (fun ζ => Fp (ζ + ε * I) ζ) {ζ | -K < ζ.im ∧ ζ.im + ε < K}
  holo : DifferentiableOn ℂ D {ζ | |ζ.im| < K}
  axis : ∀ σ : ℝ, |σ| < K → Tendsto (fun ε : ℝ => Fm (σ * I - ε * I) (σ * I) - Fp (σ * I + ε * I) (σ * I)) (𝓝[>] 0) (𝓝 (D (σ * I)))

variable {K R : ℝ} {Fm Fp E : ℂ → ℂ → ℂ} {D : ℂ → ℂ}

/-- The regulated commutator at the real distance `t`. -/
def jmp (Fm Fp : ℂ → ℂ → ℂ) (t ε : ℝ) (ζ : ℂ) : ℂ := Fm (ζ + t - ε * I) ζ - Fp (ζ + t + ε * I) ζ

/-- Two regulators. -/
theorem jmp_cauchy (h : Charge K R Fm Fp E D) {ζ : ℂ} {t e C : ℝ} (ht : |t| < R) (h1 : -K < ζ.im - e) (h2 : ζ.im + e < K)
    (hC : ∀ s : ℝ, |s| ≤ e → ‖E (ζ + t + s * I) ζ‖ ≤ C) {a b : ℝ} (ha : a ∈ Ioc 0 e) (hb : b ∈ Ioc 0 e) :
    ‖jmp Fm Fp t a ζ - jmp Fm Fp t b ζ‖ ≤ 2 * C * |a - b| := by
  have cv : Convex ℝ (Ioc 0 e) := convex_Ioc _ _
  have l1 (s : ℝ) : HasDerivAt (fun s : ℝ => (ζ + t - s * I : ℂ)) (-I) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const I).const_sub (ζ + t : ℂ)
  have l2 (s : ℝ) : HasDerivAt (fun s : ℝ => (ζ + t + s * I : ℂ)) I s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const I).const_add (ζ + t : ℂ)
  have d (s : ℝ) (hs : s ∈ Ioc 0 e) : HasDerivWithinAt (fun s => jmp Fm Fp t s ζ) ((-I) • E (ζ + t - s * I) ζ - I • E (ζ + t + s * I) ζ) (Ioc 0 e) s := by
    have s0 := hs.1
    have s1 := hs.2
    refine HasDerivAt.hasDerivWithinAt (HasDerivAt.sub ?_ ?_)
    · exact (h.before (ζ + t - s * I) ζ (by simp; linarith) (by simp; linarith) (by linarith) (by simpa using ht)).scomp s (l1 s)
    · exact (h.after (ζ + t + s * I) ζ (by linarith) (by simp; linarith) (by simp; linarith) (by simpa using ht)).scomp s (l2 s)
  have bd (s : ℝ) (hs : s ∈ Ioc 0 e) : ‖(-I) • E (ζ + t - s * I) ζ - I • E (ζ + t + s * I) ζ‖ ≤ 2 * C := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_neg, norm_I, one_mul, one_mul]
    have a := hC (-s) (by rw [abs_neg, abs_of_pos hs.1]; exact hs.2)
    have b := hC s (by rw [abs_of_pos hs.1]; exact hs.2)
    have e1 : (ζ + t + ((-s : ℝ) : ℂ) * I : ℂ) = ζ + t - s * I := by push_cast; ring
    rw [e1] at a
    linarith
  simpa [Real.norm_eq_abs] using cv.norm_image_sub_le_of_norm_hasDerivWithin_le d bd hb ha

/-- `E` is bounded near a vertical segment, also for the times `ζ` near a given one. -/
theorem side_bound (h : Charge K R Fm Fp E D) {ζ : ℂ} (hζ : |ζ.im| < K) {T : ℝ} (hT : T < R) (T0 : 0 ≤ T) : ∃ e > 0, ∃ C, 0 ≤ C ∧
    ∀ z ∈ Metric.closedBall ζ e, |z.im| + e < K ∧ ∀ t : ℝ, |t| ≤ T → ∀ s : ℝ, |s| ≤ e → ‖E (z + t + s * I) z‖ ≤ C := by
  let e := (K - |ζ.im|) / 4
  have e0 : 0 < e := by simp only [e]; linarith
  have im (z : ℂ) (hz : z ∈ Metric.closedBall ζ e) : |z.im| ≤ |ζ.im| + e := by
    have a := (abs_im_le_norm (z - ζ)).trans (by simpa [dist_eq_norm] using hz : ‖z - ζ‖ ≤ e)
    rw [sub_im] at a
    have := abs_sub_abs_le_abs_sub z.im ζ.im
    linarith
  have K4 : |ζ.im| + 4 * e = K := by simp only [e]; ring
  let Q : Set (ℂ × ℝ × ℝ) := Metric.closedBall ζ e ×ˢ Icc (-T) T ×ˢ Icc (-e) e
  have cQ : IsCompact Q := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have c : ContinuousOn (fun q : ℂ × ℝ × ℝ => E (q.1 + q.2.1 + q.2.2 * I) q.1) Q := by
    refine h.side.comp (f := fun q : ℂ × ℝ × ℝ => ((q.1 + q.2.1 + q.2.2 * I : ℂ), q.1)) (by fun_prop) fun q hq => ?_
    have a := im _ hq.1
    have b := abs_le.2 hq.2.1
    have c := abs_le.2 hq.2.2
    refine ⟨?_, by simp only; linarith, by simpa using b.trans_lt hT⟩
    have : |(q.1 + q.2.1 + q.2.2 * I : ℂ).im| ≤ |q.1.im| + |q.2.2| := by simpa using abs_add q.1.im q.2.2
    simp only; linarith
  obtain ⟨C, hC⟩ := cQ.exists_bound_of_continuousOn c
  refine ⟨e, e0, C, (norm_nonneg _).trans (hC (ζ, 0, 0) ⟨Metric.mem_closedBall_self e0.le, by simpa using T0, by simpa using e0.le⟩), fun z hz => ⟨?_, ?_⟩⟩
  · have := im z hz; linarith
  · exact fun t ht s hs => hC (z, t, s) ⟨hz, abs_le.1 ht, abs_le.1 hs⟩

/-- A Cauchy bound gives a limit with the same bound. -/
theorem limit_of_cauchy {g : ℝ → ℂ} {e C : ℝ} (e0 : 0 < e) (h : ∀ a ∈ Ioc 0 e, ∀ b ∈ Ioc 0 e, ‖g a - g b‖ ≤ C * |a - b|) :
    ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε ε0 => ?_⟩)
  have C0 : 0 < |C| + 1 := by positivity
  let d := min e (ε / (|C| + 1))
  have d0 : 0 < d := lt_min e0 (div_pos ε0 C0)
  refine ⟨g '' Ioo 0 d, image_mem_map (Ioo_mem_nhdsGT d0), ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have m (x : ℝ) (hx : x ∈ Ioo 0 d) : x ∈ Ioc 0 e := ⟨hx.1, hx.2.le.trans (min_le_left _ _)⟩
  have ab : |a - b| < d := by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  rw [dist_eq_norm]
  calc _ ≤ C * |a - b| := h a (m a ha) b (m b hb)
    _ ≤ |C| * |a - b| := mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)
    _ ≤ (|C| + 1) * |a - b| := by nlinarith [abs_nonneg (a - b)]
    _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left (ab.trans_le (min_le_right _ _)) C0
    _ = ε := by field_simp

theorem bound_of_cauchy {g : ℝ → ℂ} {e C : ℝ} {L : ℂ} (h : ∀ a ∈ Ioc 0 e, ∀ b ∈ Ioc 0 e, ‖g a - g b‖ ≤ C * |a - b|) (hL : Tendsto g (𝓝[>] 0) (𝓝 L))
    {a : ℝ} (ha : a ∈ Ioc 0 e) : ‖g a - L‖ ≤ C * a := by
  have l1 : Tendsto (fun b => ‖g a - g b‖) (𝓝[>] 0) (𝓝 ‖g a - L‖) := (tendsto_const_nhds.sub hL).norm
  have l2 : Tendsto (fun b : ℝ => C * |a - b|) (𝓝[>] 0) (𝓝 (C * a)) := by
    have : Tendsto (fun b : ℝ => C * |a - b|) (𝓝 0) (𝓝 (C * |a - 0|)) := Continuous.tendsto (by fun_prop) 0
    rw [sub_zero, abs_of_pos ha.1] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto l1 l2 ?_
  filter_upwards [Ioc_mem_nhdsGT (ha.1.trans_le ha.2)] with b hb using h a ha b hb

/-- The limit at real distance zero. -/
theorem jmp_zero (h : Charge K R Fm Fp E D) (hR : 0 < R) {ζ : ℂ} (hζ : |ζ.im| < K) : Tendsto (fun ε => jmp Fm Fp 0 ε ζ) (𝓝[>] 0) (𝓝 (D ζ)) := by
  have R0 : |(0 : ℝ)| < R := by simpa using hR
  have ca (z : ℂ) (hz : |z.im| < K) : ∃ L, Tendsto (fun ε => jmp Fm Fp 0 ε z) (𝓝[>] 0) (𝓝 L) := by
    obtain ⟨e, e0, C, _, hC⟩ := side_bound h hz (T := 0) hR le_rfl
    obtain ⟨c1, c2⟩ := hC z (Metric.mem_closedBall_self e0.le)
    have := neg_abs_le z.im
    have := le_abs_self z.im
    exact limit_of_cauchy e0 fun a ha b hb => jmp_cauchy h R0 (by linarith) (by linarith) (fun s hs => c2 0 (by simp) s hs) ha hb
  choose! L hL using ca
  let U : Set ℂ := {z | |z.im| < K}
  have oU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have cU : Convex ℝ U := by
    have : U = Complex.imLm ⁻¹' Metric.ball 0 K := by ext z; simp [U]
    rw [this]; exact (convex_ball _ _).linear_preimage _
  have dL : DifferentiableOn ℂ L U := by
    intro z hz
    obtain ⟨e, e0, C, C0, hC⟩ := side_bound h hz (T := 0) hR le_rfl
    have mem (w : ℂ) (hw : w ∈ Metric.ball z e) : w ∈ U ∧ -K < w.im - e ∧ w.im + e < K := by
      have a := (hC w (Metric.ball_subset_closedBall hw)).1
      have := neg_abs_le w.im
      have := le_abs_self w.im
      exact ⟨by change |w.im| < K; linarith, by linarith, by linarith⟩
    have tu : TendstoUniformlyOn (fun ε => jmp Fm Fp 0 ε) L (𝓝[>] 0) (Metric.ball z e) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ δ0
      filter_upwards [Ioo_mem_nhdsGT (lt_min e0 (show 0 < δ / (2 * C + 1) by positivity))] with a ha w hw
      obtain ⟨m0, m1, m2⟩ := mem w hw
      have b := bound_of_cauchy (e := e) (C := 2 * C) (fun a ha b hb => jmp_cauchy h R0 m1 m2
        (fun s hs => (hC w (Metric.ball_subset_closedBall hw)).2 0 (by simp) s hs) ha hb) (hL w m0) (a := a) ⟨ha.1, ha.2.le.trans (min_le_left _ _)⟩
      rw [dist_comm, dist_eq_norm]
      have c := ha.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at c
      nlinarith [ha.1]
    have d : DifferentiableOn ℂ L (Metric.ball z e) := by
      refine tu.tendstoLocallyUniformlyOn.differentiableOn ?_ Metric.isOpen_ball
      filter_upwards [Ioc_mem_nhdsGT e0] with a ha
      have a1 := (h.holo_before a ha.1).mono (s := Metric.ball z e) fun w hw => ⟨by have := (mem w hw).2.1; linarith [ha.2], by linarith [(mem w hw).2.2]⟩
      have a2 := (h.holo_after a ha.1).mono (s := Metric.ball z e) fun w hw => ⟨by linarith [(mem w hw).2.1], by have := (mem w hw).2.2; linarith [ha.2]⟩
      exact (a1.sub a2).congr fun w _ => by simp [jmp]
    exact ((d z (Metric.mem_ball_self e0)).differentiableAt (Metric.ball_mem_nhds z e0)).differentiableWithinAt
  have K0 : 0 < K := (abs_nonneg _).trans_lt hζ
  have e := eq_of_axis oU cU.isPreconnected dL h.holo (s₀ := 0) (by simpa [U] using K0) (by
    filter_upwards [Ioo_mem_nhds (show -K < 0 by linarith) K0] with s hs
    have s1 : |s| < K := abs_lt.2 hs
    refine tendsto_nhds_unique (hL (s * I) (by simpa using s1)) ?_
    simpa [jmp] using h.axis s s1)
  rw [← e (show ζ ∈ U from hζ)]
  exact hL ζ hζ

/-- **The limit of the commutator** at every real distance `t` with `|t| < R`. -/
theorem jmp_lim (h : Charge K R Fm Fp E D) {ζ : ℂ} (hζ : |ζ.im| < K) {t : ℝ} (ht : |t| < R) : Tendsto (fun ε => jmp Fm Fp t ε ζ) (𝓝[>] 0) (𝓝 (D ζ)) := by
  have hR : 0 < R := (abs_nonneg t).trans_lt ht
  obtain ⟨e, e0, C, C0, hC⟩ := side_bound h hζ ht (abs_nonneg t)
  obtain ⟨c1, c2⟩ := hC ζ (Metric.mem_closedBall_self e0.le)
  have i1 := neg_abs_le ζ.im
  have i2 := le_abs_self ζ.im
  have small (θ : ℝ) (hθ : θ ∈ uIcc 0 t) : |θ| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hθ
  have lin (c : ℂ) (θ : ℝ) : HasDerivAt (fun θ : ℝ => (ζ + θ + c : ℂ)) 1 θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp.const_add ζ).add_const c
  -- the flux through the sides
  let J : ℝ → ℂ := fun s => ∫ θ in (0 : ℝ)..t, E (ζ + θ + s * I) ζ
  have cE (s : ℝ) (hs : |s| ≤ e) : ContinuousOn (fun θ : ℝ => E (ζ + θ + s * I) ζ) (uIcc 0 t) := by
    refine h.side.comp (f := fun θ : ℝ => ((ζ + θ + s * I : ℂ), ζ)) (by fun_prop) fun θ hθ => ⟨?_, hζ, by simpa using (small θ hθ).trans_lt ht⟩
    have : |(ζ + θ + s * I : ℂ).im| ≤ |ζ.im| + |s| := by simpa using abs_add ζ.im s
    simp only; linarith
  have lJ (g : ℝ → ℝ) (hg : Continuous g) (g0 : g 0 = 0) (ge : ∀ a ∈ Ioc 0 e, |g a| ≤ e) : Tendsto (fun a => J (g a)) (𝓝[>] 0) (𝓝 (J 0)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (by simp) ?_
    · filter_upwards [Ioc_mem_nhdsGT e0] with a ha
      exact (((cE _ (ge a ha)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    · filter_upwards [Ioc_mem_nhdsGT e0] with a ha
      exact Eventually.of_forall fun θ hθ => c2 θ (small θ (uIoc_subset_uIcc hθ)) _ (ge a ha)
    · refine Eventually.of_forall fun θ hθ => ?_
      have m := small θ (uIoc_subset_uIcc hθ)
      have o : IsOpen {p : ℂ × ℂ | |p.1.im| < K ∧ |p.2.im| < K ∧ |p.1.re - p.2.re| < R} :=
        (isOpen_lt (by fun_prop : Continuous fun p : ℂ × ℂ => |p.1.im|) continuous_const).inter
          ((isOpen_lt (by fun_prop : Continuous fun p : ℂ × ℂ => |p.2.im|) continuous_const).inter
            (isOpen_lt (by fun_prop : Continuous fun p : ℂ × ℂ => |p.1.re - p.2.re|) continuous_const))
      have at0 := h.side.continuousAt (o.mem_nhds (show ((ζ + θ + (0 : ℝ) * I : ℂ), ζ) ∈ _ from ⟨by simpa using hζ, hζ, by simpa using m.trans_lt ht⟩))
      have c : ContinuousAt (fun a : ℝ => ((ζ + θ + (g a : ℝ) * I : ℂ), ζ)) 0 := by fun_prop
      have := ContinuousAt.comp (g := uncurry E) (f := fun a : ℝ => ((ζ + θ + (g a : ℝ) * I : ℂ), ζ)) (x := 0) (by simp only [g0]; exact at0) c
      have t := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [comp_def, g0] using t
  have key : ∀ᶠ a in 𝓝[>] 0, jmp Fm Fp t a ζ = jmp Fm Fp 0 a ζ + (J (-a) - J a) := by
    filter_upwards [Ioc_mem_nhdsGT e0] with a ha
    have a0 := ha.1
    have a1 := ha.2
    have n1 : |-a| ≤ e := by rw [abs_neg, abs_of_pos a0]; exact a1
    have n2 : |a| ≤ e := by rw [abs_of_pos a0]; exact a1
    have p := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (f := fun θ : ℝ => Fm (ζ + θ + (-a : ℝ) * I) ζ)
      (f' := fun θ => E (ζ + θ + (-a : ℝ) * I) ζ) (fun θ hθ => by
        simpa using (h.before (ζ + θ + (-a : ℝ) * I) ζ (by simp; linarith) (by simp; linarith) (by linarith)
          (by simpa using (small θ hθ).trans_lt ht)).comp θ (lin _ θ)) (cE _ n1).intervalIntegrable
    have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (f := fun θ : ℝ => Fp (ζ + θ + a * I) ζ)
      (f' := fun θ => E (ζ + θ + a * I) ζ) (fun θ hθ => by
        simpa using (h.after (ζ + θ + a * I) ζ (by linarith) (by simp; linarith) (by simp; linarith)
          (by simpa using (small θ hθ).trans_lt ht)).comp θ (lin _ θ)) (cE _ n2).intervalIntegrable
    have sg (z : ℂ) : z + ((-a : ℝ) : ℂ) * I = z - a * I := by push_cast; ring
    simp only [J, p, q, jmp, sg]
    ring
  have lim := (jmp_zero h hR hζ).add ((lJ (fun a => -a) continuous_neg neg_zero fun a ha => by rw [abs_neg, abs_of_pos ha.1]; exact ha.2).sub
    (lJ id continuous_id rfl fun a ha => by rw [id, abs_of_pos ha.1]; exact ha.2))
  rw [sub_self, add_zero] at lim
  exact lim.congr' (key.mono fun a ha => ha.symm)

/-- **The error of the regulator.** -/
theorem jmp_bound (h : Charge K R Fm Fp E D) {ζ : ℂ} {t e C : ℝ} (ht : |t| < R) (h1 : |ζ.im| + e < K)
    (hC : ∀ s : ℝ, |s| ≤ e → ‖E (ζ + t + s * I) ζ‖ ≤ C) {a : ℝ} (ha : a ∈ Ioc 0 e) : ‖jmp Fm Fp t a ζ - D ζ‖ ≤ 2 * C * a := by
  have i1 := neg_abs_le ζ.im
  have i2 := le_abs_self ζ.im
  exact bound_of_cauchy (fun a ha b hb => jmp_cauchy h ht (by linarith) (by linarith) hC ha hb)
    (jmp_lim h (by have := ha.1.trans_le ha.2; linarith) ht) ha

end WardReal
