import Recon.Stmt.Family

/-! # The leaf `FamilyAnalysis` from its nodes -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open LatticeDag.Energy

namespace Recon.Family

variable {X : Model}

theorem mem_ball (g : X.Good) {x : ℝ} (h : x ∈ Icc X.lo X.hi) : (x : ℂ) ∈ Metric.ball (0 : ℂ) X.R := by
  have := g.R; have := g.lo; have := g.hi
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- The common subsequence. -/
theorem raw_of (m : Montel) (g : X.Good) : ∃ c : ℕ → ℕ, StrictMono c ∧ ∃ D P d, Raw X c D P d := by
  obtain ⟨M, hM⟩ := g.size
  obtain ⟨C, hC⟩ := g.coupling
  let e : ℕ ≃ ℕ × ℕ × Fin 3 := (@Denumerable.eqv _ (Classical.choice (nonempty_denumerable (ℕ × ℕ × Fin 3)))).symm
  let G : ℕ × ℕ × Fin 3 → ℕ → ℂ → ℂ := fun a N =>
    ![X.F a.1 (N + a.2.1 * X.K), X.FP a.1 (N + a.2.1 * X.K), deriv (X.b a.1 (N + a.2.1 * X.K))] a.2.2
  let B : ℕ × ℕ × Fin 3 → ℝ := fun a => ![Real.exp (M * X.V a.1), Real.exp (M * X.V a.1), C] a.2.2
  have bd : ∀ a N, DifferentiableOn ℂ (G a N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖G a N z‖ ≤ B a := by
    rintro ⟨i, l, t⟩ N
    obtain ⟨f1, f2, f3⟩ := hM i (N + l * X.K)
    obtain ⟨b1, b2⟩ := hC i (N + l * X.K)
    fin_cases t
    · exact ⟨f1, fun z hz => (f3 z hz).1⟩
    · exact ⟨f2, fun z hz => (f3 z hz).2⟩
    · exact ⟨b1.deriv Metric.isOpen_ball, b2⟩
  obtain ⟨c, hc, h, hh⟩ := m X.R (fun a => G (e a)) (fun a => B (e a)) g.R fun a N => bd (e a) N
  have k (i l : ℕ) (t : Fin 3) := hh (e.symm (i, l, t))
  simp only [e.apply_symm_apply] at k
  exact ⟨c, hc, fun i l => h (e.symm (i, l, 0)), fun i l => h (e.symm (i, l, 1)), fun i l => h (e.symm (i, l, 2)),
    fun i l => ⟨(k i l 0).1, (k i l 1).1, (k i l 2).1⟩, fun i l => (k i l 0).2, fun i l => (k i l 1).2, fun i l => (k i l 2).2⟩

/-- The real part of a holomorphic function on the interval. -/
theorem analytic_re (g : X.Good) {f : ℂ → ℂ} (h : DifferentiableOn ℂ f (Metric.ball 0 X.R)) :
    AnalyticOnNhd ℝ (fun x : ℝ => (f x).re) (Icc X.lo X.hi) := fun x hx => by
  have a : AnalyticAt ℝ f (x : ℂ) := (h.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball g hx))).restrictScalars
  have b : AnalyticAt ℝ (fun y : ℝ => f (y : ℂ)) x := a.comp_of_eq (Complex.ofRealCLM.analyticAt x) rfl
  exact (Complex.reCLM.analyticAt _).comp b

theorem lt' (g : X.Good) : X.lo < X.hi := by linarith [g.C₁, g.lt]

/-- The real limits. -/
theorem lim_of (qu : Quotient) (mo : LimitMoment) (sl : Slopes) (el : EnergyLimit) (re : Recursion) (am : AnalyticMoment) (g : X.Good)
    {c : ℕ → ℕ} (hc : StrictMono c) {D P d} (h : Raw X c D P d) : ∃ D r d, Lim X c D r d := by
  obtain ⟨mom, fin⟩ := mo am X g c D P d hc h
  have tF (i l) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : Tendsto (fun j => X.F i (c j + l * X.K) x) atTop (𝓝 (D i l x)) :=
    (h.F i l).tendsto_at (mem_ball g hx)
  have tP (i l) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : Tendsto (fun j => X.FP i (c j + l * X.K) x) atTop (𝓝 (P i l x)) :=
    (h.FP i l).tendsto_at (mem_ball g hx)
  have tF' (i l) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) := (Complex.continuous_re.tendsto _).comp (tF i l hx)
  have tP' (i l) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) := (Complex.continuous_re.tendsto _).comp (tP i l hx)
  have D0 (i l) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : 0 ≤ (D i l x).re :=
    ge_of_tendsto' (tF' i l hx) fun j => (g.real i _ x hx).2.1.le
  have P0 (i l) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : 0 ≤ (P i l x).re :=
    ge_of_tendsto' (tP' i l hx) fun j => (g.real i _ x hx).2.2.2.1
  have Dim (i l) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : (D i l x).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (tF i l hx))
      (tendsto_const_nhds.congr fun j => ((g.real i _ x hx).1).symm)
  have go (l : ℕ) : Tendsto (fun j => c j + l * X.K) atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right _ _) hc.tendsto_atTop
  have PD (i l) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : (P i l x).re ≤ (D i l x).re := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    exact le_of_tendsto_of_tendsto (tP' i l hx) ((tF' i l hx).add_const ε) ((go l).eventually (g.twist i x hx ε he))
  choose r hr hr' using fun i l => qu X.lo X.hi (fun x => (D i l x).re) (fun x => (P i l x).re) (lt' g) (analytic_re g (h.holo i l).1)
    (analytic_re g (h.holo i l).2.1) (fun x hx => ⟨P0 i l hx, PD i l hx⟩) (fin i l)
  have q (i l) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) (h0 : (D i l x).re ≠ 0) : r i l x = (P i l x).re / (D i l x).re :=
    eq_div_of_mul_eq h0 (hr' i l x hx).2.2
  refine ⟨fun i l x => (D i l x).re, r, fun i l x => (d i l x).re, ?_⟩
  refine ⟨fun i l => ⟨analytic_re g (h.holo i l).1, fun x hx => D0 i l hx, fin i l⟩,
    fun i l => ⟨hr i l, fun x hx => ⟨(hr' i l x hx).1, (hr' i l x hx).2.1⟩⟩, fun i l => (analytic_re g (h.holo i l).2.2).continuousOn,
    sl X g c D P d hc h, fun i l x hx => tF' i l hx, fun i l x hx h0 => ?_, fun i l x hx h0 h1 => ?_, ?_, ?_, fun i l => ?_⟩
  · rw [q i l hx h0]
    exact ((tP' i l hx).div (tF' i l hx) h0).congr fun j => (g.ratio i _ x hx).symm
  · have hx' := Ioo_subset_Icc_self hx
    have p0 : (P i l x).re ≠ 0 := fun e => h1 (by rw [q i l hx' h0, e, zero_div])
    have := el X g c D P d hc h i l x hx h0 p0
    have e : r i l =ᶠ[𝓝 x] fun y : ℝ => (P i l y).re / (D i l y).re := by
      filter_upwards [(analytic_re g (h.holo i l).1 x hx').continuousAt.eventually_ne h0, Icc_mem_nhds hx.1 hx.2] with y hy hy'
      exact q i l hy' hy
    unfold en
    rwa [show logDeriv (r i l) x = logDeriv (fun y : ℝ => (P i l y).re / (D i l y).re) x by
      rw [logDeriv_apply, logDeriv_apply, e.deriv_eq, e.eq_of_nhds]]
  · obtain ⟨θ, h0, C, hC, k⟩ := mom
    refine ⟨θ, h0, C, hC, fun i l => le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Icc (.of_forall fun x hx => ?_)) (k i l)⟩
    have : ‖D i l x‖ = (D i l x).re := by
      rw [show D i l x = (((D i l x).re : ℝ) : ℂ) from Complex.ext rfl (Dim i l hx), Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
        abs_of_nonneg (D0 i l hx)]
    simp only [ham, this]
  · obtain ⟨A, hA⟩ := g.small
    obtain ⟨M, hM⟩ := g.size
    let S := ∑ i ∈ Finset.range X.k, |M * X.V i|
    refine ⟨A + S, fun i hi l x hx => ?_⟩
    have a : Real.exp (-A) ≤ (P i l x).re := ge_of_tendsto' (tP' i l hx) fun j => hA i hi _ x hx
    have b : (D i l x).re ≤ Real.exp S := by
      refine le_of_tendsto' (tF' i l hx) fun j => ((Complex.re_le_norm _).trans (((hM i _).2.2 x (mem_ball g hx)).1)).trans ?_
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M * X.V i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hi)))
    have h1 := hr' i l x hx
    have p := a.trans_eq h1.2.2.symm
    have : Real.exp (-A) ≤ r i l x * Real.exp S := p.trans (mul_le_mul_of_nonneg_left b h1.1)
    rw [neg_add, Real.exp_add, Real.exp_neg S, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact this
  · obtain ⟨s, hs, k⟩ := re X g c D P d hc h fin i l
    refine ⟨s, hs, fun x hx hn => ?_⟩
    obtain ⟨y, hy, a, b, e⟩ := k x hx hn
    exact ⟨y, hy, by rw [q _ _ ⟨by linarith [hx.1, g.C₁], hx.2⟩ a, q _ _ hy b, e]⟩

variable {X : Model} {c : ℕ → ℕ} {D r d : ℕ → ℕ → ℝ → ℝ}

theorem log_eq (g : X.Good) {i l : ℕ} {x : ℝ} (hd : d i l x ≠ 0) :
    logDeriv (r i l) x = -(4 * Real.pi ^ 2 / 3) * X.V i * (d i l x * en X r d i l x) := by
  have pi0 := Real.pi_pos.ne'
  have := (g.V i).ne'
  unfold en
  field_simp
  ring

theorem int_mul (L : Lim X c D r d) (i l : ℕ) (h : IntegrableOn (en X r d i l) (Icc X.lo X.hi)) :
    IntegrableOn (fun x => d i l x * en X r d i l x) (Icc X.lo X.hi) :=
  IntegrableOn.continuousOn_mul (L.hd i l) h isCompact_Icc

theorem slope_ne (L : Lim X c D r d) (i l : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : d i l x ≠ 0 := by
  obtain ⟨a, a0, C, hC⟩ := L.slope
  exact (a0.trans_le (hC i l x hx).1).ne'

theorem inner_sub (g : X.Good) : Icc (X.lo + X.C₁) X.hi ⊆ Icc X.lo X.hi := Icc_subset_Icc_left (by linarith [g.C₁])

/-- The logarithm of the ratio is the integral of the energy. -/
theorem primitive (g : X.Good) (L : Lim X c D r d) (pos : ∀ i l, ∀ x ∈ Icc X.lo X.hi, 0 < r i l x)
    (int : ∀ i l, IntegrableOn (en X r d i l) (Icc X.lo X.hi)) (i : ℕ) :
    ∫ x in Icc (X.lo + X.C₁) X.hi, 4 * (Real.pi ^ 2 / 3 * d i 0 x * en X r d i 0 x) =
      -(Real.log (r i 0 X.hi) / X.V i) - -(Real.log (r i 0 (X.lo + X.C₁)) / X.V i) := by
  have le : X.lo + X.C₁ ≤ X.hi := g.lt.le
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(Real.log (r i 0 x) / X.V i)) (fun x hx => ?_) ?_
  · rw [uIcc_of_le le] at hx
    have hx := inner_sub g hx
    have h1 := ((((L.hr i 0).1 x hx).differentiableAt.hasDerivAt.log (pos i 0 x hx).ne').div_const (X.V i)).neg
    refine h1.congr_deriv ?_
    have h2 := log_eq (r := r) g (slope_ne L i 0 hx)
    rw [logDeriv_apply] at h2
    rw [h2]
    have := (g.V i).ne'
    generalize en X r d i 0 x = e
    field_simp
    ring
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le le]
    refine (((int_mul L i 0 (int i 0)).mono_set (inner_sub g)).const_mul (4 * (Real.pi ^ 2 / 3))).congr (.of_forall fun x => ?_)
    ring

/-- Almost every coupling is inside the interval and is not a zero of the vacuum. -/
theorem ae_good (g : X.Good) (L : Lim X c D r d) (i : ℕ) :
    ∀ᵐ x ∂volume.restrict (Icc (X.lo + X.C₁) X.hi), x ∈ Ioo X.lo X.hi ∧ D i 0 x ≠ 0 := by
  have f := (((L.hD i 0).2.2.union (finite_singleton X.lo)).union (finite_singleton X.hi)).measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.2 f)] with x hx hn
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hn
  have hx := inner_sub g hx
  exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hn.1.2), lt_of_le_of_ne hx.2 hn.2⟩, fun h => hn.1.1 ⟨hx, h⟩⟩

/-- **The conclusion of the leaf from the limits.** -/
theorem result_of (g : X.Good) (L : Lim X c D r d) (pos : ∀ i l, ∀ x ∈ Icc X.lo X.hi, 0 < r i l x)
    (int : ∀ i l, IntegrableOn (en X r d i l) (Icc X.lo X.hi))
    (van : ∀ ε > 0, ∀ᶠ i in atTop, ∀ l, ∀ x ∈ Icc X.lo X.hi, |-(Real.log (r i l x) / X.V i)| ≤ ε) :
    X.Result c (fun i => en X r d i 0) (fun i x => -(Real.log (r i 0 x) / X.V i)) (fun i x => Real.pi ^ 2 / 3 * d i 0 x) (ham X D · 0) := by
  obtain ⟨a, a0, C, hC⟩ := L.slope
  have sub := inner_sub g
  have V (i) := (g.V i).ne'
  have z (j) : c j + 0 * X.K = c j := by simp
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ⟨(int i 0).mono_set sub, ?_⟩, ⟨Real.pi ^ 2 / 3 * a, by positivity, Real.pi ^ 2 / 3 * C,
    fun i x hx => ?_⟩, fun i => ?_, fun i => ?_, ?_, fun ε he => (van ε he).mono fun i h x hx => h 0 x (sub hx)⟩
  · filter_upwards [ae_good g L i] with x hx
    have h := L.vacuum i 0 x (Ioo_subset_Icc_self hx.1)
    simp only [z] at h
    have p : 0 < D i 0 x := lt_of_le_of_ne ((L.hD i 0).2.1 x (Ioo_subset_Icc_self hx.1)) (Ne.symm hx.2)
    rwa [ham, mul_neg, neg_neg, mul_div_cancel₀ _ (V i), Real.exp_log p]
  · filter_upwards [ae_good g L i] with x hx
    have h := L.ratio i 0 x (Ioo_subset_Icc_self hx.1) hx.2
    simp only [z] at h
    rwa [mul_neg, neg_neg, mul_div_cancel₀ _ (V i), Real.exp_log (pos i 0 x (Ioo_subset_Icc_self hx.1))]
  · filter_upwards [ae_good g L i] with x hx
    have h := L.energy i 0 x hx.1 hx.2 (pos i 0 x (Ioo_subset_Icc_self hx.1)).ne'
    simpa only [z] using h
  · refine (((int_mul L i 0 (int i 0)).mono_set sub).const_mul (Real.pi ^ 2 / 3)).congr (.of_forall fun x => ?_)
    ring
  · exact ⟨mul_le_mul_of_nonneg_left (hC i 0 x (sub hx)).1 (by positivity), mul_le_mul_of_nonneg_left (hC i 0 x (sub hx)).2 (by positivity)⟩
  · rw [← primitive g L pos int i, integral_const_mul]
  · have : ContinuousOn (D i 0) (Icc (X.lo + X.C₁) X.hi) := (L.hD i 0).1.continuousOn.mono sub
    exact ((Real.measurable_log.comp_aemeasurable (this.aemeasurable measurableSet_Icc)).div_const _).neg
  · obtain ⟨θ, h0, B, hB, k⟩ := L.moment
    exact ⟨θ, h0, B, hB, fun i => (lintegral_mono_set sub).trans (k i 0)⟩

/-- **The leaf from the nodes.** -/
theorem familyAnalysis_of (m : Montel) (qu : Quotient) (nz : NoZero) (mo : LimitMoment) (sl : Slopes) (el : EnergyLimit) (re : Recursion)
    (su : EnergySum) (po : Positive) (va : Vanish) : FamilyAnalysis := by
  intro am X g
  obtain ⟨c, hc, D₀, P₀, d₀, raw⟩ := raw_of m g
  obtain ⟨D, r, d, L⟩ := lim_of qu mo sl el re am g hc raw
  obtain ⟨int, neg⟩ := su X g c D r d hc L
  have pos := po X g c D r d hc L fun i l h => nz X.lo X.hi (r i l) (lt' g) (L.hr i l).1 (fun x hx => ((L.hr i l).2 x hx).1) h
    (IntegrableOn.congr_fun ((int_mul L i l (int i l h)).const_mul (-(4 * Real.pi ^ 2 / 3) * X.V i))
      (fun x hx => (log_eq g (slope_ne L i l hx)).symm) measurableSet_Icc)
  have ex (i l) : ∃ x ∈ Icc X.lo X.hi, r i l x ≠ 0 := ⟨X.lo, left_mem_Icc.2 (lt' g).le, (pos i l _ (left_mem_Icc.2 (lt' g).le)).ne'⟩
  have int' (i l) := int i l (ex i l)
  exact ⟨c, hc, _, _, _, _, result_of g L pos int' (va X g c D r d hc L pos int' fun ε he => (neg ε he).mono fun i h l => h l (ex i l))⟩

end Recon.Family
#print axioms Recon.Family.familyAnalysis_of
