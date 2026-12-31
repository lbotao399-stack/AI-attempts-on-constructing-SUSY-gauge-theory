import Mathlib

/-! A holomorphic function in the upper half plane with pointwise zero vertical limits is zero. -/

noncomputable section

open scoped ContDiff Topology

open MeasureTheory Filter Complex Set

namespace LatticeGap

def upper : Set ℂ := {w | 0 < w.im}

theorem upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

theorem upper_conn : IsPreconnected upper := (convex_halfSpace_im_gt 0).isPreconnected

/-- Holomorphic dependence of an integral over a compact set. -/
theorem holo_int {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {U : Set ℂ} (hU : IsOpen U) (K : X → ℂ → ℂ)
    (hc : ContinuousOn (fun p : X × ℂ => K p.1 p.2) (univ ×ˢ U))
    (hd : ∀ x, DifferentiableOn ℂ (K x) U) (H : X → ℂ) (Hc : Continuous H)
    (Hs : HasCompactSupport H) {w : ℂ} (hw : w ∈ U) :
    HasDerivAt (fun w => ∫ x, K x w * H x ∂μ) (∫ x, deriv (K x) w * H x ∂μ) w := by
  obtain ⟨R, R0, hR⟩ := Metric.isOpen_iff.mp hU w hw
  set r := R / 3 with hr
  have r0 : 0 < r := by positivity
  have sub : Metric.closedBall w (2 * r) ⊆ U :=
    (Metric.closedBall_subset_ball (by rw [hr]; linarith)).trans hR
  have cx (z) (hz : z ∈ U) : Continuous fun x => K x z :=
    hc.comp_continuous (f := fun x => (x, z)) (by fun_prop) fun x => ⟨mem_univ _, hz⟩
  have ci (z) (hz : z ∈ U) : Integrable (fun x => K x z * H x) μ :=
    ((cx z hz).mul Hc).integrable_of_hasCompactSupport Hs.mul_left
  obtain ⟨M, hM⟩ := (Hs.isCompact.prod (isCompact_closedBall w (2 * r))).exists_bound_of_continuousOn
    (hc.mono (prod_mono (subset_univ _) sub))
  have db (x) (z) (hz : z ∈ Metric.ball w r) : ‖deriv (K x) z * H x‖ ≤ M / r * ‖H x‖ := by
    by_cases hx : x ∈ tsupport H
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have s : Metric.closedBall z r ⊆ Metric.closedBall w (2 * r) := by
        refine Metric.closedBall_subset_closedBall' ?_
        have := Metric.mem_ball.mp hz
        linarith
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le r0 ?_ fun u hu =>
        hM (x, u) ⟨hx, s (Metric.sphere_subset_closedBall hu)⟩
      refine ((hd x).mono ?_).diffContOnCl
      rw [closure_ball _ r0.ne']
      exact s.trans sub
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w x => K x w * H x)
    (F' := fun w x => deriv (K x) w * H x) (bound := fun x => M / r * ‖H x‖) (Metric.ball_mem_nhds w r0) ?_ (ci w hw) ?_
    (Eventually.of_forall fun x z hz => db x z hz) ?_ (Eventually.of_forall fun x z hz => ?_)).2
  · filter_upwards [hU.mem_nhds hw] with z hz using (ci z hz).aestronglyMeasurable
  · -- the derivative is a limit of difference quotients
    have t : Tendsto (fun n : ℕ => w + ((r / (n + 1) : ℝ) : ℂ)) atTop (𝓝[≠] w) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp this).const_add w
      · have : (r / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        rw [mem_compl_iff, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact this
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) x => slope (K x) w (w + ((r / (n + 1) : ℝ) : ℂ)) * H x) (fun n => ?_)
      (Eventually.of_forall fun x => ?_)
    · have m : w + ((r / (n + 1) : ℝ) : ℂ) ∈ U := by
        refine sub ?_
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        refine (div_le_self r0.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans (by linarith)
      simp only [slope_def_field]
      exact ((((cx _ m).sub (cx _ hw)).div_const _).mul Hc).aestronglyMeasurable
    · have := ((hasDerivAt_iff_tendsto_slope.mp ((hd x).differentiableAt (hU.mem_nhds hw)).hasDerivAt).comp t).mul_const (H x)
      exact this
  · exact ((Hc.norm.integrable_of_hasCompactSupport Hs.norm).const_mul _)
  · have : z ∈ U := sub ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))) hz)
    exact (((hd x).differentiableAt (hU.mem_nhds this)).hasDerivAt).mul_const _

variable {g : ℂ → ℂ}

theorem line_cont (hd : DifferentiableOn ℂ g upper) {y : ℝ} (hy : 0 < y) :
    Continuous fun s : ℝ => g (s + y * I) :=
  hd.continuousOn.comp_continuous (by fun_prop) fun s => by simpa [upper] using hy

/-- Pointwise limits give a uniform bound over some interval. -/
theorem baire_bound (hd : DifferentiableOn ℂ g upper)
    (h0 : ∀ s : ℝ, Tendsto (fun ε : ℝ => g (s + ε * I)) (𝓝[>] 0) (𝓝 0)) :
    ∃ (M c r : ℝ), 0 < r ∧ ∀ s ∈ Metric.ball c r, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖g (s + ε * I)‖ ≤ M := by
  let E (n : ℕ) : Set ℝ := {s | ∀ ε ∈ Ioc (0 : ℝ) 1, ‖g (s + ε * I)‖ ≤ n}
  have cl (n) : IsClosed (E n) := by
    have : E n = ⋂ ε ∈ Ioc (0 : ℝ) 1, {s : ℝ | ‖g (s + ε * I)‖ ≤ n} := by ext; simp [E]
    rw [this]
    exact isClosed_biInter fun ε hε => isClosed_le (line_cont hd hε.1).norm continuous_const
  have cov : ⋃ n, E n = univ := by
    refine eq_univ_of_forall fun s => ?_
    have a : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖g (s + ε * I)‖ < 1 := by
      have := (h0 s).norm
      rw [norm_zero] at this
      exact this.eventually_lt_const one_pos
    obtain ⟨δ, δ0, hδ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp a
    have δ0 : 0 < δ := δ0
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := δ) (b := (1 : ℝ))).exists_bound_of_continuousOn
      (f := fun ε : ℝ => g (s + ε * I)) (hd.continuousOn.comp (by fun_prop) fun ε hε => by
        simpa [upper] using δ0.trans_le hε.1)
    obtain ⟨n, hn⟩ := exists_nat_ge (max 1 C)
    refine mem_iUnion.mpr ⟨n, fun ε hε => ?_⟩
    rcases lt_or_ge ε δ with h | h
    · exact (hδ ⟨hε.1, h⟩ : ‖g (s + ε * I)‖ < 1).le.trans ((le_max_left _ _).trans hn)
    · exact (hC ε ⟨h, hε.2⟩).trans ((le_max_right _ _).trans hn)
  obtain ⟨n, c, hc⟩ := nonempty_interior_of_iUnion_of_closed cl cov
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  exact ⟨n, c, r, r0, fun s hs => interior_subset (hr hs)⟩

/-- `∫ g(w + s) η(s) ds`. -/
def moll (g : ℂ → ℂ) (η : ℝ → ℝ) (w : ℂ) : ℂ := ∫ s : ℝ, g (w + s) * η s

theorem moll_deriv (hd : DifferentiableOn ℂ g upper) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) {w : ℂ} (hw : w ∈ upper) :
    HasDerivAt (moll g η) (-moll g (deriv η) w) w := by
  have mem (s : ℝ) {z : ℂ} (hz : z ∈ upper) : z + s ∈ upper := by simpa [upper] using hz
  have hsC : HasCompactSupport fun s => (η s : ℂ) := hs.comp_left (g := Complex.ofReal) (by simp)
  have dg : ∀ z ∈ upper, HasDerivAt g (deriv g z) z := fun z hz =>
    (hd.differentiableAt (upper_open.mem_nhds hz)).hasDerivAt
  have a := holo_int volume upper_open (fun (s : ℝ) w => g (w + s))
    (hd.continuousOn.comp (by fun_prop) fun p hp => mem p.1 hp.2)
    (fun s z hz => ((dg _ (mem s hz)).comp_add_const z (s : ℂ)).differentiableAt.differentiableWithinAt)
    (fun s => (η s : ℂ)) (by have := hη.continuous; fun_prop) hsC hw
  have e : (∫ s : ℝ, deriv (fun w => g (w + s)) w * (η s : ℂ)) = -moll g (deriv η) w := by
    have d1 (s : ℝ) : HasDerivAt (fun s : ℝ => g (w + s)) (deriv g (w + s)) s := by
      have := (dg _ (mem s hw)).comp_const_add w (s : ℂ)
      exact this.comp_ofReal
    have d2 (s : ℝ) : HasDerivAt (fun s : ℝ => (η s : ℂ)) ((deriv η s : ℝ) : ℂ) s :=
      ((hη.differentiable (by simp)) s).hasDerivAt.ofReal_comp
    have dη : Continuous (deriv η) := hη.continuous_deriv (by simp)
    have cg : Continuous fun s : ℝ => g (w + s) :=
      hd.continuousOn.comp_continuous (by fun_prop) fun s => mem s hw
    have cg' : Continuous fun s : ℝ => deriv g (w + s) :=
      (hd.deriv upper_open).continuousOn.comp_continuous (by fun_prop) fun s => mem s hw
    have cη := hη.continuous
    have hsd : HasCompactSupport fun s => ((deriv η s : ℝ) : ℂ) :=
      hs.deriv.comp_left (g := Complex.ofReal) (by simp)
    have := integral_mul_deriv_eq_deriv_mul_of_integrable (fun s _ => d1 s) (fun s _ => d2 s)
      ((cg.mul (by fun_prop)).integrable_of_hasCompactSupport hsd.mul_left)
      ((cg'.mul (by fun_prop)).integrable_of_hasCompactSupport hsC.mul_left)
      ((cg.mul (by fun_prop)).integrable_of_hasCompactSupport hsC.mul_left)
    rw [moll, this, neg_neg]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only []
    rw [((dg _ (mem s hw)).comp_add_const w (s : ℂ)).deriv]
  rw [← e]
  exact a

/-- The mollified function goes to zero uniformly near the interval. -/
theorem moll_small (hd : DifferentiableOn ℂ g upper)
    (h0 : ∀ s : ℝ, Tendsto (fun ε : ℝ => g (s + ε * I)) (𝓝[>] 0) (𝓝 0)) {M c r : ℝ}
    (hM : ∀ s ∈ Metric.ball c (3 * r), ∀ ε ∈ Ioc (0 : ℝ) 1, ‖g (s + ε * I)‖ ≤ M) (r0 : 0 < r)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : tsupport ψ ⊆ Metric.closedBall 0 r) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ y0 > (0 : ℝ), ∀ t ∈ Metric.ball c r, ∀ y ∈ Ioo (0 : ℝ) y0, ‖moll g ψ (t + y * I)‖ ≤ δ := by
  set S : Set ℝ := Metric.closedBall c (2 * r)
  have sub : S ⊆ Metric.ball c (3 * r) := Metric.closedBall_subset_ball (by linarith)
  have cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) ((subset_tsupport _).trans hs)
  obtain ⟨B, hB⟩ := hψ.bounded_above_of_compact_support cs
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have lim : Tendsto (fun y : ℝ => ∫ u in S, ‖g (u + y * I)‖ * B) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict S)
      (l := 𝓝[>] (0 : ℝ)) (F := fun (y : ℝ) (u : ℝ) => ‖g (u + y * I)‖ * B) (f := fun _ => 0)
      (fun _ => M * B) ?_ ?_ ?_ ?_
    · simpa using this
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((line_cont hd hy).norm.mul continuous_const).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with y hy
      refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
        (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hM u (sub hu) y hy) B0
    · haveI : IsFiniteMeasure (volume.restrict S) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      exact integrable_const _
    · refine Eventually.of_forall fun u => ?_
      simpa using ((h0 u).norm).mul_const B
  obtain ⟨y0, y00, hy⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp (lim.eventually_lt_const δ0)
  refine ⟨y0, y00, fun t ht y hy' => ?_⟩
  refine le_trans ?_ (le_of_lt (hy hy' : (∫ u in S, ‖g (u + y * I)‖ * B) < δ))
  have e : moll g ψ (t + y * I) = ∫ u : ℝ, g (u + y * I) * ψ (u - t) := by
    rw [moll, ← integral_sub_right_eq_self _ t]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only []
    congr 2
    push_cast; ring
  rw [e, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun u => ?_)
  · rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact ((line_cont hd hy'.1).norm.mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  · by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    · have : ψ (u - t) = 0 := by
        by_contra h
        have h1 := hs (subset_tsupport _ h)
        refine hu ?_
        rw [Metric.mem_closedBall, Real.dist_eq] at h1 ⊢
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have := abs_add_le (u - t) (t - c)
        rw [sub_zero] at h1
        rw [show u - c = u - t + (t - c) by ring]
        linarith
      rw [indicator_of_notMem hu, this]; simp

theorem moll_zero (hd : DifferentiableOn ℂ g upper)
    (h0 : ∀ s : ℝ, Tendsto (fun ε : ℝ => g (s + ε * I)) (𝓝[>] 0) (𝓝 0)) {M c r : ℝ}
    (hM : ∀ s ∈ Metric.ball c (3 * r), ∀ ε ∈ Ioc (0 : ℝ) 1, ‖g (s + ε * I)‖ ≤ M) (r0 : 0 < r)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Metric.closedBall 0 r) {y : ℝ} (hy : 0 < y) :
    moll g η (c + y * I) = 0 := by
  have cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) ((subset_tsupport _).trans hs)
  -- `|G(t + i y)| ≤ δ y`
  have small {δ : ℝ} (δ0 : 0 < δ) : ∃ y0 > (0 : ℝ), ∀ t ∈ Metric.ball c r, ∀ y ∈ Ioo (0 : ℝ) y0,
      ‖moll g η (t + y * I)‖ ≤ δ * y := by
    obtain ⟨y0, y00, h1⟩ := moll_small hd h0 hM r0 (hη.continuous_deriv (by simp))
      ((closure_minimal support_deriv_subset (isClosed_tsupport η)).trans hs) δ0
    refine ⟨y0, y00, fun t ht y hy => ?_⟩
    refine le_of_forall_pos_le_add fun e e0 => ?_
    obtain ⟨y1, y10, h2⟩ := moll_small hd h0 hM r0 hη.continuous hs e0
    set x := min (y1 / 2) y with hx
    have x0 : 0 < x := lt_min (by positivity) hy.1
    have xy : x ≤ y := min_le_right _ _
    have b := h2 t ht x ⟨x0, (min_le_left _ _).trans_lt (by linarith)⟩
    have d : ∀ u ∈ Icc x y, HasDerivWithinAt (fun u : ℝ => moll g η (t + u * I))
        (-moll g (deriv η) (t + u * I) * I) (Icc x y) u := fun u hu => by
      have k : (t + u * I : ℂ) ∈ upper := by simpa [upper] using x0.trans_le hu.1
      have a : HasDerivAt (fun u : ℝ => (t + u * I : ℂ)) I u := by
        simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_add (t : ℂ)
      exact (HasDerivAt.comp u (moll_deriv hd hη cs k) a).hasDerivWithinAt
    have m := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := δ) d (fun u hu => by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
      exact h1 t ht u ⟨x0.trans_le hu.1, hu.2.trans_lt hy.2⟩) (left_mem_Icc.mpr xy) (right_mem_Icc.mpr xy)
    have n := norm_sub_norm_le (moll g η (t + y * I)) (moll g η (t + x * I))
    rw [Real.norm_of_nonneg (by linarith)] at m
    have : δ * (y - x) ≤ δ * y := mul_le_mul_of_nonneg_left (by linarith) δ0.le
    linarith
  set F : ℂ → ℂ := fun z => if 0 < z.im then moll g η z else 0 with hF
  set U : Set ℂ := {z | c - r < z.re} ∩ {z | z.re < c + r} with hU
  have Uo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have Uc : IsPreconnected U :=
    ((convex_halfSpace_re_gt (c - r)).inter (convex_halfSpace_re_lt (c + r))).isPreconnected
  have dF : DifferentiableOn ℂ F U := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_trichotomy 0 z.im with h | h | h
    · refine (moll_deriv hd hη cs h).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [upper_open.mem_nhds h] with w hw using if_pos hw
    · refine HasDerivAt.differentiableAt (f' := 0) ?_
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro δ δ0
      obtain ⟨y0, y00, hb⟩ := small δ0
      have o : IsOpen {w : ℂ | w.im < y0} := isOpen_lt Complex.continuous_im continuous_const
      filter_upwards [Uo.mem_nhds hz, o.mem_nhds (show z.im < y0 by rw [← h]; exact y00)] with w hw hw'
      have z0 : F z = 0 := if_neg h.not_lt
      rw [z0, smul_zero, sub_zero, sub_zero]
      by_cases p : 0 < w.im
      · have i := hb w.re (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2, show c - r < w.re from hw.1, show w.re < c + r from hw.2]) w.im ⟨p, hw'⟩
        rw [Complex.re_add_im] at i
        rw [show F w = _ from if_pos p]
        refine i.trans (mul_le_mul_of_nonneg_left ?_ δ0.le)
        have := Complex.abs_im_le_norm (w - z)
        rw [Complex.sub_im, ← h, sub_zero] at this
        exact (le_abs_self _).trans this
      · rw [show F w = _ from if_neg p, norm_zero]; positivity
    · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
      exact if_neg (not_lt.mpr (le_of_lt hw))
  have p1 : (c - I : ℂ) ∈ U := by simp [hU, r0]
  have p2 : (c + y * I : ℂ) ∈ U := by simp [hU, r0]
  have := (dF.analyticOnNhd Uo).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const Uc p1
    (show F =ᶠ[𝓝 _] fun _ => 0 by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
        (show (c - I : ℂ).im < 0 by simp)] with w hw
      exact if_neg (not_lt.mpr (le_of_lt hw))) p2
  rwa [show F (c + y * I) = _ from if_pos (by simpa using hy)] at this

/-- A test density near the point `x` sees the value of a continuous function there. -/
theorem peak {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℂ} {v : ℂ} {φ : X → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (i : Integrable φ μ) (j : Integrable (fun x => f x * φ x) μ)
    (p : 0 < ∫ x, φ x ∂μ) (hn : ∀ x, φ x ≠ 0 → ‖f x - v‖ ≤ ‖v‖ / 2)
    (h0 : ∫ x, f x * φ x ∂μ = 0) : v = 0 := by
  have iv : Integrable (fun x => v * (φ x : ℂ)) μ := i.ofReal.const_mul v
  have e : ∫ x, (f x - v) * φ x ∂μ = -(v * (∫ x, φ x ∂μ : ℝ)) := by
    simp only [sub_mul]
    rw [integral_sub j iv, h0, zero_sub, integral_const_mul, integral_complex_ofReal]
  have b : ‖∫ x, (f x - v) * φ x ∂μ‖ ≤ ∫ x, ‖v‖ / 2 * φ x ∂μ := by
    refine norm_integral_le_of_norm_le (i.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ x)]
    by_cases h : φ x = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hn x h) (hφ x)
  rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le, integral_const_mul] at b
  have := le_of_mul_le_mul_right b p
  exact norm_le_zero_iff.mp (by linarith)

theorem radial_unique (hd : DifferentiableOn ℂ g upper)
    (h0 : ∀ s : ℝ, Tendsto (fun ε : ℝ => g (s + ε * I)) (𝓝[>] 0) (𝓝 0)) {w : ℂ} (hw : 0 < w.im) :
    g w = 0 := by
  obtain ⟨M, c, R, R0, hM⟩ := baire_bound hd h0
  set r := R / 3 with hr
  have r0 : 0 < r := by positivity
  have hM' : ∀ s ∈ Metric.ball c (3 * r), ∀ ε ∈ Ioc (0 : ℝ) 1, ‖g (s + ε * I)‖ ≤ M := by
    rw [show 3 * r = R by rw [hr]; ring]; exact hM
  -- zero on the vertical line over `c`
  have line {y : ℝ} (hy : 0 < y) : g (c + y * I) = 0 := by
    by_contra v0
    set f : ℝ → ℂ := fun s => g (c + y * I + s) with hf
    have cf : Continuous f := hd.continuousOn.comp_continuous (by fun_prop) fun s => by
      simpa [upper] using hy
    have f0 : f 0 = g (c + y * I) := by simp [hf]
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.continuousAt_iff.mp (cf.continuousAt (x := 0)) (‖f 0‖ / 2)
      (by rw [f0]; exact half_pos (norm_pos_iff.mpr v0))
    set q := min ρ r
    have q0 : 0 < q := lt_min ρ0 r0
    let b : ContDiffBump (0 : ℝ) := ⟨q / 2, q, by positivity, by linarith⟩
    have s : tsupport (b : ℝ → ℝ) ⊆ Metric.closedBall 0 r := by
      rw [b.tsupport_eq]
      exact Metric.closedBall_subset_closedBall (min_le_right _ _)
    have z := moll_zero hd h0 hM' r0 (b.contDiff (n := ⊤)) s hy
    refine v0 (f0 ▸ peak volume (f := f) (φ := b) (fun x => b.nonneg) b.integrable ?_ b.integral_pos
      (fun x hx => ?_) z)
    · have := b.continuous
      exact (cf.mul (by fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)))
    · have : x ∈ Function.support b := hx
      rw [b.support_eq] at this
      rw [← dist_eq_norm]
      exact (hρ (lt_of_lt_of_le (Metric.mem_ball.mp this) (min_le_left _ _))).le
  have fr : ∃ᶠ z in 𝓝[≠] (c + I : ℂ), g z = 0 := by
    have t : Tendsto (fun n : ℕ => (c + ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I : ℂ)) atTop
        (𝓝[≠] (c + I : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h => ?_⟩
      · have a := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
        have := (((Complex.continuous_ofReal.tendsto _).comp a).mul_const I).const_add (c : ℂ)
        simpa using this
      · have := congrArg Complex.im h
        have k : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          Complex.I_re] at this
        linarith
    exact t.frequently (Frequently.of_forall fun n => line (by positivity))
  exact (hd.analyticOnNhd upper_open).eqOn_zero_of_preconnected_of_frequently_eq_zero upper_conn
    (show (c + I : ℂ) ∈ upper by simp [upper]) fr hw

end LatticeGap
