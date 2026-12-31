import Mathlib

/-!
# Functions of one complex variable

A holomorphic function on the lower half plane whose limit at each real point, along the vertical line, is zero vanishes. No bound is assumed: Baire's
theorem gives one near some interval.
-/

namespace TargetReconstruction.Wick
open Complex MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

/-- An integral over a compact set of a function that is continuous, and holomorphic in the parameter, is holomorphic. -/
theorem differentiableOn_setIntegral {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K) {U : Set ℂ} (hU : IsOpen U) {F : ℂ → X → ℂ}
    (hc : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (U ×ˢ K)) (hd : ∀ x ∈ K, DifferentiableOn ℂ (fun z => F z x) U) :
    DifferentiableOn ℂ (fun z => ∫ x in K, F z x ∂μ) U := by
  intro z hz
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp hU z hz
  have sub : Metric.closedBall z (r/2) ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hr
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z (r/2)).prod hK).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono sub Subset.rfl))
  have fin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have cx : ∀ w ∈ U, ContinuousOn (F w) K := fun w hw =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hw, hx⟩
  have ms : ∀ w ∈ U, AEStronglyMeasurable (F w) (μ.restrict K) := fun w hw =>
    (cx w hw).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  have dr : ∀ x ∈ K, ∀ w ∈ Metric.ball z (r/4), HasDerivAt (fun z => F z x) (deriv (fun z => F z x) w) w := fun x hx w hw =>
    ((hd x hx).differentiableAt (hU.mem_nhds (sub (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hw))))).hasDerivAt
  have bd : ∀ x ∈ K, ∀ w ∈ Metric.ball z (r/4), ‖deriv (fun z => F z x) w‖ ≤ M / (r/4) := by
    intro x hx w hw
    have s : Metric.closedBall w (r/4) ⊆ Metric.closedBall z (r/2) :=
      Metric.closedBall_subset_closedBall' (by have := Metric.mem_ball.mp hw; linarith)
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ fun v hv => ?_
    · refine DifferentiableOn.diffContOnCl ((hd x hx).mono ?_)
      exact Metric.closure_ball_subset_closedBall.trans (s.trans sub)
    · exact hM (v,x) ⟨s (Metric.sphere_subset_closedBall hv), hx⟩
  have md : AEStronglyMeasurable (fun x => deriv (fun z => F z x) z) (μ.restrict K) := by
    -- the derivative is a limit of difference quotients along a sequence
    let u : ℕ → ℂ := fun n => ((r/4 / ((n:ℝ)+2) : ℝ) : ℂ)
    have u0 : ∀ n, u n ≠ 0 := fun n => by simp only [u, ne_eq, ofReal_eq_zero]; positivity
    have ub : ∀ n, z + u n ∈ U := fun n => sub (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
      refine (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])).trans (by linarith))
    have ut : Tendsto u atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall u0⟩
      have h : Tendsto (fun n : ℕ => r/4 / ((n:ℝ)+2)) atTop (𝓝 0) :=
        Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _
      simpa [u, Function.comp_def] using (continuous_ofReal.tendsto 0).comp h
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun n x => (u n)⁻¹ • (F (z + u n) x - F z x)) (fun n => ?_) ?_
    · exact AEStronglyMeasurable.const_smul (𝕜 := ℂ) ((ms _ (ub n)).sub (ms _ hz)) ((u n)⁻¹)
    · refine (ae_restrict_mem hK.measurableSet).mono fun x hx => ?_
      exact (dr x hx z (Metric.mem_ball_self (by linarith))).tendsto_slope_zero.comp ut
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K) (F := F) (F' := fun w x => deriv (fun z => F z x) w)
    (x₀ := z) (bound := fun _ => M / (r/4)) (Metric.ball_mem_nhds z (show 0 < r/4 by linarith))
    (Filter.mem_of_superset (hU.mem_nhds hz) ms) ((cx z hz).integrableOn_compact hK) md
    ((ae_restrict_mem hK.measurableSet).mono bd) (integrable_const _) ((ae_restrict_mem hK.measurableSet).mono dr)
  exact k.2.differentiableAt.differentiableWithinAt

/-- The lower half plane. -/
def lower : Set ℂ := {z | z.im < 0}

theorem isOpen_lower : IsOpen lower := isOpen_lt continuous_im continuous_const
theorem convex_lower : Convex ℝ lower := convex_halfSpace_im_lt 0

variable {g : ℂ → ℂ}

theorem sub_mem_lower (t : ℝ) {ε : ℝ} (h : 0 < ε) : (t:ℂ) - ε * I ∈ lower := by simp [lower, h]

/-- Baire's theorem: near some interval the function is bounded. -/
theorem exists_bound (hg : DifferentiableOn ℂ g lower)
    (h0 : ∀ t : ℝ, Tendsto (fun ε : ℝ => g (t - ε * I)) (𝓝[>] 0) (𝓝 0)) :
    ∃ a b M : ℝ, a < b ∧ ∀ t ∈ Icc a b, ∀ ε ∈ Ioc (0:ℝ) 1, ‖g (t - ε * I)‖ ≤ M := by
  let E : ℕ → Set ℝ := fun n => {t | ∀ ε ∈ Ioc (0:ℝ) 1, ‖g (t - ε * I)‖ ≤ n}
  have closed : ∀ n, IsClosed (E n) := by
    intro n
    simp only [E, setOf_forall]
    refine isClosed_iInter fun ε => isClosed_iInter fun hε => isClosed_le (Continuous.norm ?_) continuous_const
    exact hg.continuousOn.comp_continuous (by fun_prop) fun t => sub_mem_lower t hε.1
  have cover : ⋃ n, E n = univ := by
    refine eq_univ_of_forall fun t => mem_iUnion.mpr ?_
    have ev := (h0 t).norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))
    obtain ⟨δ, δ0, hδ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp ev
    have δ0 : (0:ℝ) < δ := δ0
    have c : ContinuousOn (fun ε : ℝ => g (t - ε * I)) (Icc (δ/2) 1) :=
      hg.continuousOn.comp (by fun_prop) fun ε hε => sub_mem_lower t (by linarith [hε.1])
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
    obtain ⟨n, hn⟩ := exists_nat_ge (max 1 M)
    refine ⟨n, fun ε hε => ?_⟩
    rcases lt_or_ge ε (δ/2) with h | h
    · exact (le_of_lt (hδ ⟨hε.1, by linarith⟩)).trans ((le_max_left _ _).trans hn)
    · exact (hM ε ⟨h, hε.2⟩).trans ((le_max_right _ _).trans hn)
  obtain ⟨n, t, ht⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior t ht
  refine ⟨t - r/2, t + r/2, n, by linarith, fun s hs => interior_subset (hr ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]

/-- The harmonic function `c² - x² + y² + 4cy` is the real part of this polynomial. -/
def poly (t₀ c : ℝ) (z : ℂ) : ℂ := c^2 - (z - t₀)^2 - 4*c*I*(z - t₀)

theorem poly_re (t₀ c : ℝ) (z : ℂ) : (poly t₀ c z).re = c^2 - (z.re - t₀)^2 + z.im^2 + 4*c*z.im := by
  simp [poly, pow_two]; ring

/-- A region below the interval of length `2c` around `t₀`. -/
def region (t₀ c : ℝ) : Set ℂ := {z | -(2*c) < z.im ∧ z.im < 0 ∧ 0 < (poly t₀ c z).re}

theorem isOpen_region (t₀ c : ℝ) : IsOpen (region t₀ c) := by
  have : Continuous (poly t₀ c) := by unfold poly; fun_prop
  exact (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_im continuous_const).inter (isOpen_lt continuous_const (continuous_re.comp this)))

theorem closure_region (t₀ c : ℝ) : closure (region t₀ c) ⊆ {z | -(2*c) ≤ z.im ∧ z.im ≤ 0 ∧ 0 ≤ (poly t₀ c z).re} := by
  have : Continuous (poly t₀ c) := by unfold poly; fun_prop
  refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) ?_
  exact (isClosed_le continuous_const continuous_im).inter
    ((isClosed_le continuous_im continuous_const).inter (isClosed_le continuous_const (continuous_re.comp this)))

theorem region_re {t₀ c : ℝ} (c0 : 0 < c) {z : ℂ} (h : -(2*c) ≤ z.im ∧ z.im ≤ 0 ∧ 0 ≤ (poly t₀ c z).re) : |z.re - t₀| ≤ c := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [poly_re] at h3
  exact abs_le_of_sq_le_sq (by nlinarith) c0.le

theorem region_nonempty (t₀ : ℝ) {c : ℝ} (c0 : 0 < c) : (t₀:ℂ) - (c/8 : ℝ) * I ∈ region t₀ c := by
  refine ⟨?_, ?_, ?_⟩
  · simp; linarith
  · simp [c0]
  · rw [poly_re]; simp; nlinarith [sq_pos_of_pos c0]

theorem region_bounded (t₀ : ℝ) {c : ℝ} (c0 : 0 < c) : Bornology.IsBounded (region t₀ c) := by
  refine (Metric.isBounded_closedBall (x := (t₀:ℂ)) (r := 3*c)).subset fun z hz => ?_
  have h := region_re c0 (closure_region t₀ c (subset_closure hz))
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have : |z.im| ≤ 2*c := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2.1]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]; linarith

/-- On the boundary of the region the imaginary part or the real part of the polynomial vanishes. -/
theorem frontier_region {t₀ c : ℝ} (c0 : 0 < c) {z : ℂ} (hz : z ∈ frontier (region t₀ c)) :
    (-(2*c) ≤ z.im ∧ z.im ≤ 0 ∧ 0 ≤ (poly t₀ c z).re) ∧ (z.im = 0 ∨ (poly t₀ c z).re = 0) := by
  rw [(isOpen_region t₀ c).frontier_eq] at hz
  have h := closure_region t₀ c hz.1
  refine ⟨h, ?_⟩
  by_contra! k
  refine hz.2 ⟨lt_of_le_of_ne h.1 fun e => ?_, lt_of_le_of_ne h.2.1 k.1, lt_of_le_of_ne h.2.2 (Ne.symm k.2)⟩
  have h3 := h.2.2
  rw [poly_re, ← e] at h3
  nlinarith [sq_nonneg (z.re - t₀), sq_pos_of_pos c0]

/-- The average over a short horizontal interval vanishes on the region. -/
theorem average_zero (hg : DifferentiableOn ℂ g lower)
    (h0 : ∀ t : ℝ, Tendsto (fun ε : ℝ => g (t - ε * I)) (𝓝[>] 0) (𝓝 0)) {t₀ c M : ℝ} (c0 : 0 < c) (c1 : c ≤ 1/4)
    (hM : ∀ t ∈ Icc (t₀ - 2*c) (t₀ + 2*c), ∀ ε ∈ Ioc (0:ℝ) 1, ‖g (t - ε * I)‖ ≤ M) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ c)
    {z : ℂ} (hz : z ∈ region t₀ c) : ∫ u in (0:ℝ)..s, g (z + u) = 0 := by
  set F : ℂ → ℂ := fun z => ∫ u in (0:ℝ)..s, g (z + u) with hF
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ ⟨by linarith, by linarith⟩ 1 ⟨one_pos, le_rfl⟩)
  have gc := hg.continuousOn
  have im_add : ∀ (z : ℂ) (u : ℝ), z ∈ lower → z + u ∈ lower := fun z u h => by simpa [lower] using h
  have dF : DifferentiableOn ℂ F lower := by
    have k := differentiableOn_setIntegral (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := s)) isOpen_lower (F := fun z u => g (z + u))
      (gc.comp (by fun_prop) fun p hp => im_add _ _ hp.1) fun u _ => hg.comp (by fun_prop) fun z hz => im_add _ _ hz
    refine k.congr fun z _ => ?_
    simp only [hF, intervalIntegral.integral_of_le s0.le, integral_Icc_eq_integral_Ioc]
  let η : ℝ → ℝ := fun δ => ∫ u in (t₀-2*c)..(t₀+2*c), ‖g (u - δ * I)‖
  have cη : ∀ δ : ℝ, 0 < δ → Continuous fun u : ℝ => ‖g (u - δ * I)‖ := fun δ hδ =>
    (gc.comp_continuous (by fun_prop) fun u => sub_mem_lower u hδ).norm
  have ηt : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    have k := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := t₀-2*c) (b := t₀+2*c)
      (F := fun (δ:ℝ) (u:ℝ) => ‖g (u - δ * I)‖) (f := fun _ => 0) (l := 𝓝[>] 0) (fun _ => M)
      (eventually_mem_nhdsWithin.mono fun δ hδ => (cη δ hδ).aestronglyMeasurable)
      (Filter.mem_of_superset (Ioc_mem_nhdsGT (one_pos : (0:ℝ) < 1)) fun δ hδ => by
        rw [mem_setOf_eq]
        refine Eventually.of_forall fun u hu => ?_
        rw [uIoc_of_le (by linarith)] at hu
        simpa using hM u ⟨hu.1.le, hu.2⟩ δ hδ)
      intervalIntegrable_const (Eventually.of_forall fun u _ => by simpa using (h0 u).norm)
    simpa [η] using k
  -- the maximum principle on the region, shifted down by `δ`
  have key : ∀ δ ∈ Ioc (0:ℝ) (1/2), ∀ q ≥ (0:ℝ),
      ‖F (z - δ * I)‖ * Real.exp (q * (poly t₀ c z).re) ≤ η δ * Real.exp (q * c^2) + s * M := by
    intro δ hδ q q0
    have η0 : 0 ≤ η δ := intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
    have low : ∀ w : ℂ, w.im ≤ 0 → w - δ * I ∈ lower := fun w hw => by
      have := hδ.1; simp [lower]; linarith
    have d : DiffContOnCl ℂ (fun w => F (w - δ * I) * exp (q * poly t₀ c w)) (region t₀ c) := by
      refine DifferentiableOn.diffContOnCl (DifferentiableOn.mul ?_ ?_)
      · exact dF.comp (by fun_prop) fun w hw => low w (closure_region t₀ c hw).2.1
      · unfold poly; fun_prop
    have nexp : ∀ w, ‖exp (q * poly t₀ c w)‖ = Real.exp (q * (poly t₀ c w).re) := fun w => by
      rw [norm_exp]; simp
    have k := norm_le_of_forall_mem_frontier_norm_le (region_bounded t₀ c0) d (C := η δ * Real.exp (q * c^2) + s * M) ?_
      (subset_closure hz)
    · simpa only [norm_mul, nexp] using k
    intro w hw
    obtain ⟨h, e⟩ := frontier_region c0 hw
    have wr := abs_le.mp (region_re c0 h)
    rw [norm_mul, nexp]
    rcases e with e | e
    · have b1 : ‖F (w - δ * I)‖ ≤ η δ := by
        have t : ∀ u : ℝ, w - δ * I + u = ((w.re + u : ℝ) : ℂ) - δ * I := fun u => by
          apply Complex.ext <;> simp [e]
        calc ‖F (w - δ * I)‖ ≤ ∫ u in (0:ℝ)..s, ‖g (w - δ * I + u)‖ := intervalIntegral.norm_integral_le_integral_norm s0.le
          _ = ∫ u in (w.re)..(w.re + s), ‖g (u - δ * I)‖ := by
            simp only [t]
            rw [intervalIntegral.integral_comp_add_left (fun u : ℝ => ‖g (u - δ * I)‖)]; simp
          _ ≤ η δ := by
            refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
              (Eventually.of_forall fun _ => norm_nonneg _) ((cη δ hδ.1).intervalIntegrable _ _)
      have b2 : Real.exp (q * (poly t₀ c w).re) ≤ Real.exp (q * c^2) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ q0)
        rw [poly_re, e]; nlinarith [sq_nonneg (w.re - t₀)]
      have := mul_le_mul b1 b2 (Real.exp_pos _).le η0
      have : 0 ≤ s * M := by positivity
      linarith
    · have b1 : ‖F (w - δ * I)‖ ≤ s * M := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := M) (f := fun u : ℝ => g (w - δ * I + u)) ?_
        · simpa [hF, abs_of_pos s0, mul_comm] using this
        intro u hu
        rw [uIoc_of_le s0.le] at hu
        have t : w - δ * I + u = ((w.re + u : ℝ) : ℂ) - ((δ - w.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [t]
        exact hM _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ⟨by linarith [hδ.1, h.2.1], by linarith [hδ.2, h.1]⟩
      rw [e, mul_zero, Real.exp_zero, mul_one]
      have : 0 ≤ η δ * Real.exp (q * c^2) := by positivity
      linarith
  have zl : z ∈ lower := hz.2.1
  have lim : ∀ q ≥ (0:ℝ), ‖F z‖ * Real.exp (q * (poly t₀ c z).re) ≤ s * M := by
    intro q q0
    have a : Tendsto (fun δ : ℝ => ‖F (z - δ * I)‖ * Real.exp (q * (poly t₀ c z).re)) (𝓝[>] 0)
        (𝓝 (‖F z‖ * Real.exp (q * (poly t₀ c z).re))) := by
      refine Tendsto.mul_const _ (Tendsto.norm ?_)
      have k : ContinuousAt (fun δ : ℝ => F (z - δ * I)) 0 := by
        refine ContinuousAt.comp (g := F) ?_ (by fun_prop)
        simpa using dF.continuousOn.continuousAt (isOpen_lower.mem_nhds zl)
      simpa using k.tendsto.mono_left nhdsWithin_le_nhds
    have b : Tendsto (fun δ => η δ * Real.exp (q * c^2) + s * M) (𝓝[>] 0) (𝓝 (s * M)) := by
      simpa using (ηt.mul_const _).add_const _
    exact le_of_tendsto_of_tendsto a b (Filter.mem_of_superset (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)) fun δ hδ => key δ hδ q q0)
  by_contra hne
  have n0 : 0 < ‖F z‖ := norm_pos_iff.mpr hne
  have u0 := hz.2.2
  have k := lim (s * M / (‖F z‖ * (poly t₀ c z).re)) (by positivity)
  have e := Real.add_one_le_exp (s * M / (‖F z‖ * (poly t₀ c z).re) * (poly t₀ c z).re)
  have := mul_le_mul_of_nonneg_left e n0.le
  have r : ‖F z‖ * (s * M / (‖F z‖ * (poly t₀ c z).re) * (poly t₀ c z).re + 1) = s * M + ‖F z‖ := by field_simp
  linarith

/-- **Boundary uniqueness in one variable.** -/
theorem lower_zero (hg : DifferentiableOn ℂ g lower)
    (h0 : ∀ t : ℝ, Tendsto (fun ε : ℝ => g (t - ε * I)) (𝓝[>] 0) (𝓝 0)) : ∀ z ∈ lower, g z = 0 := by
  obtain ⟨a, b, M, ab, hM⟩ := exists_bound hg h0
  set t₀ := (a+b)/2 with ht
  set c := min ((b-a)/4) (1/4) with hc
  have c0 : 0 < c := lt_min (by linarith) (by norm_num)
  have c2 : c ≤ (b-a)/4 := min_le_left _ _
  have hM' : ∀ t ∈ Icc (t₀ - 2*c) (t₀ + 2*c), ∀ ε ∈ Ioc (0:ℝ) 1, ‖g (t - ε * I)‖ ≤ M := fun t h =>
    hM t ⟨by linarith [h.1], by linarith [h.2]⟩
  have z1 : ∀ z ∈ region t₀ c, g (z + (c/2 : ℝ)) = 0 := by
    intro z hz
    have cont : Continuous fun u : ℝ => g (z + u) :=
      hg.continuousOn.comp_continuous (by fun_prop) fun u => by simpa [lower] using hz.2.1
    have d := (cont.integral_hasStrictDerivAt 0 (c/2)).hasDerivAt
    have e : (fun s : ℝ => ∫ u in (0:ℝ)..s, g (z + u)) =ᶠ[𝓝 (c/2)] fun _ => 0 :=
      Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith) : Ioo 0 c ∈ 𝓝 (c/2)) fun s hs =>
        average_zero hg h0 c0 (min_le_right _ _) hM' hs.1 hs.2.le hz
    exact d.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)
  set p : ℂ := (t₀:ℂ) - (c/8 : ℝ) * I with hp
  have pm : p ∈ region t₀ c := region_nonempty t₀ c0
  have ev : g =ᶠ[𝓝 (p + (c/2 : ℝ))] 0 := by
    have : Tendsto (fun w : ℂ => w - (c/2 : ℝ)) (𝓝 (p + (c/2 : ℝ))) (𝓝 p) := by
      have k : Continuous fun w : ℂ => w - (c/2 : ℝ) := by fun_prop
      simpa using k.tendsto (p + (c/2 : ℝ))
    filter_upwards [this.eventually ((isOpen_region t₀ c).mem_nhds pm)] with w hw
    simpa using z1 _ hw
  exact (hg.analyticOnNhd isOpen_lower).eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_lower.isPreconnected
    (by simpa [lower] using pm.2.1) ev

/-- A holomorphic function on a connected open set that contains the real line vanishes if it vanishes at the real points. -/
theorem zero_of_real {S : Set ℂ} (hS : IsOpen S) (hc : IsPreconnected S) (h0 : (0:ℂ) ∈ S) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ S)
    (h : ∀ t : ℝ, φ t = 0) : ∀ ζ ∈ S, φ ζ = 0 := by
  refine (hφ.analyticOnNhd hS).eqOn_zero_of_preconnected_of_frequently_eq_zero hc h0 ?_
  have t : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht⟩
    simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  exact t.frequently (Eventually.of_forall h).frequently

end
end TargetReconstruction.Wick
