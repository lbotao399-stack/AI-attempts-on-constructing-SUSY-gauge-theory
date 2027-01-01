import Recon.Stmt.Forms

/-! # The node `PointBound`

Taylor along each ray `t ↦ W (t • y)`, at `t = r`, evaluated at `t = 0`, then the mean over `y` with a bump function `ρ`. The `k`-th term is
`∑ I, ∫ y_I ρ(y) (∂_I W)(t y) dy`, which after the substitution `x = t y` and integration by parts is an integral of `W`
against a derivative of a test function. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology

open MeasureTheory Filter GoT

namespace Recon.PB

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The iterated partial derivative of the node. -/
abbrev pd {k : ℕ} (I : Fin k → Fin 4) (f : Test) : Test := _root_.LineDeriv.iteratedLineDerivOpCLM ℂ Test (fun l => EuclideanSpace.single (I l) (1 : ℝ)) f

abbrev sn (s : Finset (ℕ × ℕ)) (f : Test) : ℝ := s.sup (schwartzSeminormFamily ℂ E4 ℂ) f

/-- The monomial `y_I`. -/
def mon {k : ℕ} (I : Fin k → Fin 4) (y : E4) : ℂ := ∏ l, ((y (I l) : ℝ) : ℂ)

lemma mul_int (f g : Test) : Integrable fun x => f x * g x := by
  obtain ⟨C, hC⟩ := g.decay 0 0
  refine f.integrable.mul_bdd (c := C) g.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simpa using hC.2 x

/-- Integration by parts, one derivative. -/
lemma parts_one (v : E4) (f g : Test) : ∫ x, _root_.LineDeriv.lineDerivOpCLM ℂ Test v f x * g x = -∫ x, f x * _root_.LineDeriv.lineDerivOpCLM ℂ Test v g x := by
  have := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) f g v
  simpa only [LineDeriv.lineDerivOpCLM_apply, neg_neg] using! congrArg Neg.neg this.symm

/-- Integration by parts. The order of the derivatives is reversed. -/
lemma parts : ∀ {k : ℕ} (I : Fin k → Fin 4), ∃ I' : Fin k → Fin 4, ∀ f g : Test, ‖∫ x, pd I f x * g x‖ = ‖∫ x, f x * pd I' g x‖
  | 0, I => ⟨I, fun f g => by simp [pd]⟩
  | k + 1, I => by
    obtain ⟨J, hJ⟩ := parts (Fin.tail I)
    refine ⟨Fin.snoc J (I 0), fun f g => ?_⟩
    have e1 : pd I f = _root_.LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single (I 0) (1 : ℝ)) (pd (Fin.tail I) f) :=
      by simp only [pd, LineDeriv.iteratedLineDerivOpCLM_apply, LineDeriv.lineDerivOpCLM_apply, LineDeriv.iteratedLineDerivOp_succ_left] <;> rfl
    have e2 : pd (Fin.snoc J (I 0) : Fin (k + 1) → Fin 4) g = pd J (_root_.LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single (I 0) (1 : ℝ)) g) := by
      simp only [pd, LineDeriv.lineDerivOpCLM_apply, LineDeriv.iteratedLineDerivOpCLM_apply, LineDeriv.iteratedLineDerivOp_succ_right]
      congr 2
      · ext l; simp [Fin.init]
      · simp
    rw [e1, e2, ← hJ, parts_one, norm_neg]

/-- The seminorms of a function under a dilation. -/
lemma dilate_sn (s : Finset (ℕ × ℕ)) (h h' : Test) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (e : ∀ x, h' x = h (t⁻¹ • x)) :
    sn s h' ≤ (t⁻¹) ^ (s.sup Prod.snd) * sn s h := by
  have sn0 : 0 ≤ sn s h := apply_nonneg _ _
  have i1 : 1 ≤ t⁻¹ := (one_le_inv₀ t0).mpr t1
  refine Seminorm.finset_sup_apply_le (by positivity) fun p hp => ?_
  have l1 : SchwartzMap.seminorm ℂ p.1 p.2 h ≤ sn s h := by
    have := Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ) hp) h
    exact this
  refine SchwartzMap.seminorm_le_bound ℂ p.1 p.2 h' (by positivity) fun x => ?_
  have hd : iteratedFDeriv ℝ p.2 h' x = (iteratedFDeriv ℝ p.2 h (t⁻¹ • x)).compContinuousLinearMap fun _ => t⁻¹ • ContinuousLinearMap.id ℝ E4 := by
    have := (t⁻¹ • ContinuousLinearMap.id ℝ E4).iteratedFDeriv_comp_right (h.smooth p.2) x (i := p.2) le_rfl
    have e' : (h : E4 → ℂ) ∘ (t⁻¹ • ContinuousLinearMap.id ℝ E4) = h' := by ext x; simp [e]
    rw [e'] at this
    simpa using this
  have n1 : ‖iteratedFDeriv ℝ p.2 h' x‖ ≤ ‖iteratedFDeriv ℝ p.2 h (t⁻¹ • x)‖ * t⁻¹ ^ p.2 := by
    rw [hd]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have n2 : ‖x‖ ^ p.1 ≤ ‖t⁻¹ • x‖ ^ p.1 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) i1
  calc ‖x‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 h' x‖
      ≤ ‖t⁻¹ • x‖ ^ p.1 * (‖iteratedFDeriv ℝ p.2 h (t⁻¹ • x)‖ * t⁻¹ ^ p.2) := by gcongr
    _ = t⁻¹ ^ p.2 * (‖t⁻¹ • x‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 h (t⁻¹ • x)‖) := by ring
    _ ≤ t⁻¹ ^ (s.sup Prod.snd) * sn s h := by
      refine mul_le_mul (pow_le_pow_right₀ i1 (Finset.le_sup (f := Prod.snd) hp)) ?_ (by positivity) (by positivity)
      exact (SchwartzMap.le_seminorm ℂ p.1 p.2 h _).trans l1

/-- One term of the Taylor formula: the substitution `x = t y` and integration by parts. -/
lemma term_bound (s : Finset (ℕ × ℕ)) {k : ℕ} (I : Fin k → Fin 4) (W : Test) {r B : ℝ} (r1 : r ≤ 1)
    (hB : ∀ (i : Fin k → Fin 4) (h : Test), HasCompactSupport h → tsupport h ⊆ Metric.closedBall 0 r → ‖∫ x, pd i h x * W x‖ ≤ B * sn s h)
    (B0 : 0 ≤ B) (h : Test) (hc : HasCompactSupport h) (hs : tsupport h ⊆ Metric.closedBall 0 1) {t : ℝ} (t0 : 0 < t) (tr : t ≤ r) :
    ‖∫ y, h y * pd I W (t • y)‖ ≤ (t⁻¹) ^ (s.sup Prod.snd + 4) * (B * sn s h) := by
  have ti : t⁻¹ ≠ 0 := inv_ne_zero t0.ne'
  have c' : HasCompactSupport fun x => h (t⁻¹ • x) := hc.comp_smul ti
  let h' : Test := c'.toSchwartzMap (h.smooth'.comp (contDiff_const_smul _))
  have e (x : E4) : h' x = h (t⁻¹ • x) := rfl
  have sup : tsupport h' ⊆ Metric.closedBall 0 r := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have := hs (subset_tsupport h (a := t⁻¹ • x) hx)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ t0, mul_one] at this
    exact mem_closedBall_zero_iff.mpr (this.trans tr)
  have e1 : ∫ y, h y * pd I W (t • y) = ((t⁻¹) ^ 4 : ℝ) • ∫ x, h' x * pd I W x := by
    have := Measure.integral_comp_smul (volume : Measure E4) (fun x => h' x * pd I W x) t
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), ← inv_pow] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [e, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]
  obtain ⟨J, hJ⟩ := parts I
  have e2 : ‖∫ x, h' x * pd I W x‖ ≤ B * sn s h' := by
    refine le_trans (le_of_eq ?_) (hB J h' c' sup)
    have := hJ W h'
    simp only [mul_comm] at this ⊢
    exact this
  rw [e1, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ t⁻¹ ^ 4 * (B * (t⁻¹ ^ (s.sup Prod.snd) * sn s h)) := by
        gcongr; exact e2.trans (mul_le_mul_of_nonneg_left (dilate_sn s h h' t0 (tr.trans r1) e) B0)
    _ = _ := by ring

/-- The derivative of the Taylor polynomial in the base point is one term. -/
lemma taylor (G : ℕ → ℝ → ℂ) (hG : ∀ k t, HasDerivAt (G k) (G (k + 1) t) t) (t : ℝ) : ∀ N : ℕ,
    HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (N + 1), ((-t) ^ k / k.factorial : ℝ) • G k t) (((-t) ^ N / N.factorial : ℝ) • G (N + 1) t) t
  | 0 => by simpa using hG 0 t
  | N + 1 => by
    have p : HasDerivAt (fun t : ℝ => (-t) ^ (N + 1) / (N + 1).factorial) (-((-t) ^ N / N.factorial)) t := by
      have := (((hasDerivAt_id t).neg).pow (N + 1)).div_const ((N + 1).factorial : ℝ)
      convert! this using 1
      have : (N.factorial : ℝ) ≠ 0 := by positivity
      have : (N : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.factorial_succ, Nat.add_sub_cancel, Pi.neg_apply, id]
      push_cast
      field_simp
    have := (taylor G hG t N).add (p.smul (hG (N + 1) t))
    simp only [Finset.sum_range_succ _ (N + 1)]
    convert! this using 1
    rw [neg_smul]; abel

/-- The `k`-th derivative along a ray, times `ρ`. -/
lemma ray (W : Test) (c : ℂ) (y : E4) (k : ℕ) (t : ℝ) : HasDerivAt (fun t : ℝ => ∑ I : Fin k → Fin 4, mon I y * c * pd I W (t • y))
    (∑ I : Fin (k + 1) → Fin 4, mon I y * c * pd I W (t • y)) t := by
  have d (f : Test) : HasDerivAt (fun t : ℝ => f (t • y))
      (∑ i : Fin 4, (y i : ℂ) * _root_.LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single i (1 : ℝ)) f (t • y)) t := by
    have h1 : HasDerivAt (fun t : ℝ => t • y) y t := by simpa using (hasDerivAt_id t).smul_const y
    have := (f.differentiableAt (x := t • y)).hasFDerivAt.comp_hasDerivAt t h1
    convert! this using 1
    have ey : y = ∑ i : Fin 4, y i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      show _ = EuclideanSpace.proj (𝕜 := ℝ) j (∑ i : Fin 4, y i • EuclideanSpace.single i (1 : ℝ))
      rw [map_sum]
      simp [PiLp.single_apply]
    calc _ = ∑ i : Fin 4, fderiv ℝ f (t • y) (y i • EuclideanSpace.single i (1 : ℝ)) := by simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      _ = _ := by rw [← map_sum, ← ey]
  have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin k → Fin 4))) fun I _ => (d (pd I W)).const_mul (mon I y * c)
  convert! this using 1
  · rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : pd (Fin.cons i I : Fin (k + 1) → Fin 4) W = _root_.LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single i (1 : ℝ)) (pd I W) := by
      simp only [pd, LineDeriv.iteratedLineDerivOpCLM_apply, LineDeriv.lineDerivOpCLM_apply, LineDeriv.iteratedLineDerivOp_succ_left] <;> rfl
    have m : mon (Fin.cons i I : Fin (k + 1) → Fin 4) y = (y i : ℂ) * mon I y := by rw [mon, Fin.prod_univ_succ]; rfl
    show mon (Fin.cons i I : Fin (k + 1) → Fin 4) y * c * pd (Fin.cons i I : Fin (k + 1) → Fin 4) W (t • y) = _
    rw [e, m]
    ring

/-- The weights: `y_I ρ(y)` with one bump function `ρ`. -/
lemma weights : ∃ (ρ : Test) (h : ∀ k, (Fin k → Fin 4) → Test), ∫ y, ρ y = 1 ∧ (∀ k I y, h k I y = mon I y * ρ y) ∧
    ∀ k I, HasCompactSupport (h k I) ∧ tsupport (h k I) ⊆ Metric.closedBall 0 1 := by
  let b : ContDiffBump (0 : E4) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ρ : E4 → ℂ := fun x => (b.normed volume x : ℂ)
  have ρs : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  have ρc : HasCompactSupport ρ := b.hasCompactSupport_normed.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  have ρt : tsupport ρ ⊆ Metric.closedBall 0 1 := by
    refine (closure_mono fun x hx => ?_).trans (b.tsupport_normed_eq (μ := volume)).le
    exact fun h => hx (by simp [ρ, h])
  have ms {k : ℕ} (I : Fin k → Fin 4) : ContDiff ℝ ∞ (mon I) := contDiff_prod fun l _ =>
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (I l) : E4 →L[ℝ] ℝ).contDiff
  have hc {k : ℕ} (I : Fin k → Fin 4) : HasCompactSupport fun y => mon I y * ρ y := ρc.mul_left
  refine ⟨ρc.toSchwartzMap ρs, fun k I => (hc I).toSchwartzMap ((ms I).mul ρs), ?_, fun k I y => rfl, fun k I => ⟨hc I, ?_⟩⟩
  · show ∫ y, (b.normed volume y : ℂ) = 1
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  · exact (closure_mono (Function.support_mul_subset_right _ _)).trans ρt

/-- Taylor along the rays, integrated with the weights. -/
lemma identity (W : Test) (N : ℕ) {r : ℝ} (r0 : 0 ≤ r) (ρ : Test) (h : ∀ k, (Fin k → Fin 4) → Test) (h1 : ∫ y, ρ y = 1)
    (hh : ∀ k I y, h k I y = mon I y * ρ y) :
    W 0 = ∑ k ∈ Finset.range (N + 1), ((-r) ^ k / k.factorial : ℝ) • ∑ I, (∫ y, h k I y * pd I W (r • y)) -
      ∫ t in (0 : ℝ)..r, ((-t) ^ N / N.factorial : ℝ) • ∑ I, ∫ y, h (N + 1) I y * pd I W (t • y) := by
  let G (y : E4) (k : ℕ) (t : ℝ) : ℂ := ∑ I : Fin k → Fin 4, h k I y * pd I W (t • y)
  have dG (y k t) : HasDerivAt (G y k) (G y (k + 1) t) t := by simpa only [G, hh] using ray W (ρ y) y k t
  have cG (y k) : Continuous (G y k) := continuous_iff_continuousAt.mpr fun t => (dG y k t).continuousAt
  have pt (y : E4) : ρ y * W 0 = ∑ k ∈ Finset.range (N + 1), ((-r) ^ k / k.factorial : ℝ) • G y k r -
      ∫ t in (0 : ℝ)..r, ((-t) ^ N / N.factorial : ℝ) • G y (N + 1) t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => taylor (G y) (dG y) t N)
      (Continuous.intervalIntegrable (by have := cG y (N + 1); fun_prop) _ _), sub_sub_cancel, Finset.sum_range_succ']
    simp [G, hh, mon, pd]
  have bd {k : ℕ} (I : Fin k → Fin 4) : ∃ C, ∀ x, ‖pd I W x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (pd I W).decay 0 0
    exact ⟨C, fun x => by simpa using hC.2 x⟩
  have i1 (k) (I : Fin k → Fin 4) (t : ℝ) : Integrable fun y => h k I y * pd I W (t • y) := by
    obtain ⟨C, hC⟩ := bd I
    exact (h k I).integrable.mul_bdd (c := C) ((pd I W).continuous.comp (continuous_const_smul t)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC _)
  have i2 (k t) : Integrable fun y => G y k t := integrable_finsetSum _ fun I _ => i1 k I t
  have e2 (k t) : ∫ y, G y k t = ∑ I, ∫ y, h k I y * pd I W (t • y) := integral_finsetSum _ fun I _ => i1 k I t
  have i3 : Integrable (Function.uncurry fun (y : E4) (t : ℝ) => ((-t) ^ N / N.factorial : ℝ) • G y (N + 1) t)
      ((volume : Measure E4).prod (volume.restrict (Set.Ioc 0 r))) := by
    have : (Function.uncurry fun (y : E4) (t : ℝ) => ((-t) ^ N / N.factorial : ℝ) • G y (N + 1) t) =
        fun p => ∑ I : Fin (N + 1) → Fin 4, (h (N + 1) I p.1 * (((-p.2) ^ N / N.factorial : ℝ) : ℂ)) * pd I W (p.2 • p.1) := by
      ext ⟨y, t⟩
      simp only [Function.uncurry, G, Finset.smul_sum, Complex.real_smul]
      exact Finset.sum_congr rfl fun I _ => by ring
    rw [this]
    refine integrable_finsetSum _ fun I _ => ?_
    obtain ⟨C, hC⟩ := bd I
    have q : Integrable (fun t : ℝ => (((-t) ^ N / N.factorial : ℝ) : ℂ)) (volume.restrict (Set.Ioc 0 r)) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    exact ((h (N + 1) I).integrable.mul_prod q).mul_bdd (c := C) ((pd I W).continuous.comp (continuous_snd.smul continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC _)
  have i4 : Integrable fun y => ∫ t in (0 : ℝ)..r, ((-t) ^ N / N.factorial : ℝ) • G y (N + 1) t := by
    simp only [intervalIntegral.integral_of_le r0]
    exact i3.integral_prod_left
  have i5 (k : ℕ) : Integrable fun y => ((-r) ^ k / k.factorial : ℝ) • G y k r := (i2 k r).smul ((-r) ^ k / k.factorial : ℝ)
  calc W 0 = ∫ y, ρ y * W 0 := by rw [integral_mul_const, h1, one_mul]
    _ = _ := by
      simp only [pt]
      rw [integral_sub (integrable_finsetSum _ fun k _ => i5 k) i4, integral_finsetSum _ fun k _ => i5 k]
      simp only [integral_smul, e2]
      congr 1
      simp only [intervalIntegral.integral_of_le r0]
      rw [integral_integral_swap i3]
      simp only [integral_smul, e2]

/-- The bound for a Schwartz function `W`. -/
lemma core (s : Finset (ℕ × ℕ)) : ∃ C : ℝ, ∀ δ, 0 < δ → δ ≤ 1 → ∀ W : Test, ∀ A : ℝ, 0 ≤ A →
    (∀ j ≤ s.sup Prod.snd + 5, ∀ (i : Fin j → Fin 4) (h : Test), HasCompactSupport h → tsupport h ⊆ Metric.closedBall 0 (δ / 4) →
      ‖∫ x, pd i h x * W x‖ ≤ A / δ ^ j * sn s h) → ‖W 0‖ ≤ C * A / δ ^ (s.sup Prod.snd + 5) := by
  obtain ⟨ρ, h, h1, hh, hs⟩ := weights
  set N := s.sup Prod.snd + 4 with hN
  let K : ℝ := ∑ k ∈ Finset.range (N + 2), ∑ I, sn s (h k I)
  have K0 : 0 ≤ K := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun I _ => apply_nonneg _ _
  refine ⟨(N + 1) * (4 ^ N * K) + K, fun δ δ0 δ1 W A A0 hW => ?_⟩
  change ‖W 0‖ ≤ _ / δ ^ (N + 1)
  have S (k : ℕ) (hk : k ≤ N + 1) (t : ℝ) (t0 : 0 < t) (tr : t ≤ δ / 4) :
      ‖∑ I, ∫ y, h k I y * pd I W (t • y)‖ ≤ t⁻¹ ^ N * (A / δ ^ k * K) := by
    calc _ ≤ ∑ I, t⁻¹ ^ N * (A / δ ^ k * sn s (h k I)) := norm_sum_le_of_le _ fun I _ =>
          term_bound s I W (by linarith) (hW k hk) (by positivity) (h k I) (hs k I).1 (hs k I).2 t0 tr
      _ = t⁻¹ ^ N * (A / δ ^ k * ∑ I, sn s (h k I)) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun k => ∑ I, sn s (h k I)) (fun k _ => Finset.sum_nonneg fun I _ => apply_nonneg _ _)
          (Finset.mem_range.mpr (by omega))
  have f1 (k : ℕ) : (1 : ℝ) ≤ k.factorial := mod_cast k.factorial_pos
  have r0 : 0 < δ / 4 := by positivity
  rw [identity W N r0.le ρ h h1 hh]
  have b1 : ‖∑ k ∈ Finset.range (N + 1), ((-(δ / 4)) ^ k / k.factorial : ℝ) • ∑ I, (∫ y, h k I y * pd I W ((δ / 4) • y))‖ ≤
      (N + 1) * (4 ^ N * K * A / δ ^ (N + 1)) := by
    refine (norm_sum_le_of_le (f := _) (n := fun _ => 4 ^ N * K * A / δ ^ (N + 1)) _ fun k hk => ?_).trans (by simp)
    have hk' := Finset.mem_range.mp hk
    rw [norm_smul, norm_div, norm_pow, norm_neg, Real.norm_of_nonneg r0.le, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ δ ^ k * ((δ / 4)⁻¹ ^ N * (A / δ ^ k * K)) := by
          refine mul_le_mul ((div_le_self (by positivity) (f1 k)).trans ?_) (S k (by omega) _ r0 le_rfl) (norm_nonneg _) (by positivity)
          gcongr; linarith
      _ = 4 ^ N * K * A / δ ^ N := by rw [inv_div, div_pow]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_of_le_one δ0.le δ1 (by omega))
  have b2 : ‖∫ t in (0 : ℝ)..(δ / 4), ((-t) ^ N / N.factorial : ℝ) • ∑ I, ∫ y, h (N + 1) I y * pd I W (t • y)‖ ≤ K * A / δ ^ (N + 1) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * A / δ ^ (N + 1)) fun t ht => ?_).trans ?_
    · rw [Set.uIoc_of_le r0.le] at ht
      have t0 := ht.1
      rw [norm_smul, norm_div, norm_pow, norm_neg, Real.norm_of_nonneg t0.le, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ t ^ N * (t⁻¹ ^ N * (A / δ ^ (N + 1) * K)) :=
            mul_le_mul (div_le_self (by positivity) (f1 N)) (S (N + 1) le_rfl t t0 ht.2) (norm_nonneg _) (by positivity)
        _ = _ := by rw [inv_pow, mul_inv_cancel_left₀ (by positivity)]; ring
    · rw [sub_zero, abs_of_pos r0]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

/-- A smooth function on the slab agrees near zero with a test function. -/
lemma extend {δ : ℝ} (δ0 : 0 < δ) (W : E4 → ℂ) (hW : ContDiffOn ℝ ∞ W {x | |x 0| < δ}) :
    ∃ W' : Test, ∀ x ∈ Metric.closedBall (0 : E4) (δ / 4), W' x = W x := by
  let b : ContDiffBump (0 : E4) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have op : IsOpen {x : E4 | |x 0| < δ} := isOpen_lt (by fun_prop) continuous_const
  have c : HasCompactSupport fun x => (b x : ℂ) * W x :=
    (b.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).mul_right
  have sm : ContDiff ℝ ∞ fun x => (b x : ℂ) * W x := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport b
    · rw [b.tsupport_eq, mem_closedBall_zero_iff] at hx
      have h0 : |x 0| < δ := (PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans_lt (hx.trans_lt (by show δ / 2 < δ; linarith))
      exact (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffAt.mul (hW.contDiffAt (op.mem_nhds h0))
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  refine ⟨c.toSchwartzMap sm, fun x hx => ?_⟩
  show (b x : ℂ) * W x = W x
  rw [b.one_of_mem_closedBall hx, Complex.ofReal_one, one_mul]

end Recon.PB

namespace Recon

open PB

/-- **The node `PointBound`.** -/
theorem pointBound : PointBound := by
  intro s
  obtain ⟨C, hC⟩ := core s
  refine ⟨s.sup Prod.snd + 5, C, fun δ δ0 δ1 W hW A A0 hA => ?_⟩
  obtain ⟨W', e⟩ := extend δ0 W hW
  rw [← e 0 (Metric.mem_closedBall_self (by positivity))]
  refine hC δ δ0 δ1 W' A A0 fun j hj i h hc hs => ?_
  refine le_trans (le_of_eq ?_) (hA j hj i h hc fun x hx =>
    (PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans (mem_closedBall_zero_iff.mp (hs hx)))
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport h
  · simp only [e x (hs hx)]
  · have : pd i h x = 0 := by
      simp only [pd, LineDeriv.iteratedLineDerivOpCLM_apply]
      rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, image_eq_zero_of_notMem_tsupport fun q => hx (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) j q)]
      rfl
    simp only [this, zero_mul]

end Recon
