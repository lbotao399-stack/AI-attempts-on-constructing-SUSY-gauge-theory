import Recon.Stmt.Fixed

/-! # The integral `F(p) = ∫ h(d) e^{m(d, p) + c(p)} dd` for one pair `(m, c)`

`h` is smooth with support in a compact set `K`. The derivative in `p` is a finite sum of integrals of the same kind, and multiplication by
`m(v, p)` is, up to the sign, the derivative of `h` along `v`. -/

noncomputable section

open scoped ContDiff Topology

open MeasureTheory Filter Complex

namespace Recon.Param

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smooth, with support in `K`. -/
def Good (K : Set W) (h : W → ℂ) : Prop := ContDiff ℝ ∞ h ∧ tsupport h ⊆ K

theorem Good.compact {K : Set W} {h : W → ℂ} (hh : Good K h) (hK : IsCompact K) : HasCompactSupport h :=
  hK.of_isClosed_subset (isClosed_tsupport h) hh.2

theorem Good.zero {K : Set W} {h : W → ℂ} (hh : Good K h) {d : W} (hd : d ∉ K) : h d = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hd (hh.2 h')

theorem Good.lin {K : Set W} {h : W → ℂ} (hh : Good K h) (l : W →L[ℝ] ℝ) : Good K fun d => (l d : ℂ) * h d :=
  ⟨(ofRealCLM.contDiff.comp l.contDiff).mul hh.1, (tsupport_mul_subset_right (f := fun d => (l d : ℂ)) (g := h)).trans hh.2⟩

theorem Good.der {K : Set W} {h : W → ℂ} (hh : Good K h) (v : W) : Good K fun d => fderiv ℝ h d v := by
  refine ⟨hh.1.fderiv_right (m := ∞) (by simp) |>.clm_apply contDiff_const, (closure_minimal (fun d hd => ?_) (isClosed_tsupport h)).trans hh.2⟩
  have h1 : fderiv ℝ h d ≠ 0 := fun h0 => hd (by simp only [h0, _root_.zero_apply])
  exact support_fderiv_subset ℝ h1

section

variable [MeasurableSpace W]

def F (μ : Measure W) (m : W →L[ℝ] V →L[ℝ] ℂ) (c : V →L[ℝ] ℂ) (h : W → ℂ) (p : V) : ℂ := ∫ d, h d * cexp (m d p + c p) ∂μ

variable [BorelSpace W] [FiniteDimensional ℝ W] (μ : Measure W) [μ.IsAddHaarMeasure] {K : Set W} (hK : IsCompact K)
  (m : W →L[ℝ] V →L[ℝ] ℂ) (c : V →L[ℝ] ℂ)

include hK

omit hK [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem cont_exp (p : V) : Continuous fun d => cexp (m d p + c p) :=
  continuous_exp.comp (((m.flip p).continuous).add continuous_const)

omit [FiniteDimensional ℝ W] in
theorem int_mul {h : W → ℂ} (hh : Good K h) {g : W → ℂ} (hg : Continuous g) : Integrable (fun d => h d * g d) μ :=
  (hh.1.continuous.mul hg).integrable_of_hasCompactSupport (hh.compact hK).mul_right

theorem F_deriv {h : W → ℂ} (hh : Good K h) (p : V) :
    HasFDerivAt (F μ m c h) (∫ d, (h d * cexp (m d p + c p)) • (m d + c) ∂μ) p := by
  haveI := FiniteDimensional.proper_real W
  haveI : SecondCountableTopologyEither W (V →L[ℝ] ℂ) := ⟨Or.inl inferInstance⟩
  have cl : Continuous fun d => m d + c := m.continuous.add continuous_const
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn cl.continuousOn
  have hL' : ∀ d ∈ K, ‖m d + c‖ ≤ |L| := fun d hd => (hL d hd).trans (le_abs_self L)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun q d => h d * cexp (m d q + c q))
    (F' := fun q d => (h d * cexp (m d q + c q)) • (m d + c)) (bound := fun d => ‖h d‖ * (Real.exp (|L| * (‖p‖ + 1)) * |L|)) (Metric.ball_mem_nhds p one_pos)
    (.of_forall fun q => (hh.1.continuous.mul (cont_exp m c q)).aestronglyMeasurable) (int_mul μ hK hh (cont_exp m c p))
    ((hh.1.continuous.mul (cont_exp m c p)).smul cl).aestronglyMeasurable (.of_forall fun d q hq => ?_) ?_ (.of_forall fun d q _ => ?_)
  · by_cases hd : d ∈ K
    · have h1 : ‖q‖ ≤ ‖p‖ + 1 := by
        rw [mem_ball_iff_norm] at hq
        linarith [norm_sub_norm_le q p]
      have h2 : ‖cexp (m d q + c q)‖ ≤ Real.exp (|L| * (‖p‖ + 1)) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ((re_le_norm _).trans (((m d + c).le_opNorm q).trans ?_))
        exact mul_le_mul (hL' d hd) h1 (norm_nonneg _) (abs_nonneg _)
      refine (norm_smul_le (h d * cexp (m d q + c q)) (m d + c)).trans ?_
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h2 (hL' d hd) (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
    · refine (norm_smul_le (h d * cexp (m d q + c q)) (m d + c)).trans ?_
      rw [hh.zero hd, zero_mul, norm_zero, zero_mul, zero_mul]
  · refine (hh.1.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport ?_
    exact (hh.compact hK).norm.mul_right
  · have := ((m d + c).hasFDerivAt (x := q)).cexp.const_mul (h d)
    simpa only [_root_.add_apply, smul_smul] using this

/-- Multiplication by `m(v, p)`. -/
theorem F_parts {h : W → ℂ} (hh : Good K h) (v : W) (p : V) : m v p * F μ m c h p = -F μ m c (fun d => fderiv ℝ h d v) p := by
  have ed (d : W) : HasFDerivAt (fun d => cexp (m d p + c p)) (cexp (m d p + c p) • m.flip p) d :=
    ((m.flip p).hasFDerivAt.add_const (c p)).cexp
  have e (d : W) : fderiv ℝ (fun d => cexp (m d p + c p)) d v = cexp (m d p + c p) * m v p := by rw [(ed d).fderiv]; rfl
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := h) (g := fun d => cexp (m d p + c p)) (v := v)
    (int_mul μ hK (hh.der v) (cont_exp m c p))
    (by simp only [e]; exact int_mul μ hK hh ((cont_exp m c p).mul continuous_const))
    (int_mul μ hK hh (cont_exp m c p)) (fun d _ => hh.1.differentiable (by simp) d) fun d _ => (ed d).differentiableAt
  rw [F, F, ← this, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun d => by simp only [e]; ring)

omit hK in
/-- The function `h` of one term of the derivative. -/
def part {r : ℕ} (b : Module.Basis (Fin r) ℝ W) (h : W → ℂ) : Option (Fin r) → W → ℂ
  | none => h
  | some i => fun d => (LinearMap.toContinuousLinearMap (b.coord i) d : ℂ) * h d

omit hK [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
/-- The covector of one term of the derivative. -/
def coef {r : ℕ} (b : Module.Basis (Fin r) ℝ W) (m : W →L[ℝ] V →L[ℝ] ℂ) (c : V →L[ℝ] ℂ) : Option (Fin r) → V →L[ℝ] ℂ
  | none => c
  | some i => m (b i)

omit hK [MeasurableSpace W] [BorelSpace W] in
theorem Good.part {r : ℕ} (b : Module.Basis (Fin r) ℝ W) {h : W → ℂ} (hh : Good K h) (j : Option (Fin r)) : Good K (part b h j) := by
  cases j with
  | none => exact hh
  | some i => exact hh.lin _

theorem F_sum {r : ℕ} (b : Module.Basis (Fin r) ℝ W) {h : W → ℂ} (hh : Good K h) (p : V) :
    HasFDerivAt (F μ m c h) (∑ j, F μ m c (part b h j) p • coef b m c j) p := by
  refine (F_deriv μ hK m c hh p).congr_fderiv ?_
  symm
  have es (j : Option (Fin r)) : F μ m c (part b h j) p • coef b m c j = ∫ d, (part b h j d * cexp (m d p + c p)) • coef b m c j ∂μ :=
    (integral_smul_const (𝕜 := ℂ) (fun d => part b h j d * cexp (m d p + c p)) (coef b m c j)).symm
  rw [Finset.sum_congr rfl fun j _ => es j, ← integral_finsetSum]
  swap
  · intro j _
    exact (int_mul μ hK (hh.part b j) (cont_exp m c p)).smul_const _
  refine integral_congr_ae (.of_forall fun d => ?_)
  have e : m d = ∑ i, b.coord i d • m (b i) := by
    conv_lhs => rw [← b.sum_repr d]
    simp only [map_sum, map_smul, Module.Basis.coord_apply]
  ext q
  simp only [Fintype.sum_option, part, coef, e]
  simp [_root_.sum_apply, Finset.mul_sum]
  rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem F_contDiff {h : W → ℂ} (hh : Good K h) : ContDiff ℝ ∞ (F μ m c h) := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing h with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p => (F_deriv μ hK m c hh p).continuousAt)
  | succ n ih =>
    push_cast
    refine contDiff_succ_iff_hasFDerivAt.mpr ⟨fun p => ∑ j, F μ m c (part (Module.finBasis ℝ W) h j) p • coef (Module.finBasis ℝ W) m c j,
      ContDiff.sum fun j _ => 
      ((ContinuousLinearMap.lsmul ℝ ℂ).flip (coef (Module.finBasis ℝ W) m c j)).contDiff.comp (ih (hh.part (Module.finBasis ℝ W) j)),
      F_sum μ hK m c (Module.finBasis ℝ W) hh⟩

omit [FiniteDimensional ℝ W] in
/-- The bound without decay. -/
theorem F_bound {h : W → ℂ} (hh : Good K h) {p : V} {C : ℝ} (hC : ∀ d ∈ K, (m d p + c p).re ≤ C) :
    ‖F μ m c h p‖ ≤ Real.exp C * ∫ d, ‖h d‖ ∂μ := by
  have hi : Integrable (fun d => ‖h d‖) μ := (hh.1.continuous.integrable_of_hasCompactSupport (hh.compact hK)).norm
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun d => ?_)
  by_cases hd : d ∈ K
  · rw [norm_mul, mul_comm, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hC d hd)) (norm_nonneg _)
  · simp [hh.zero hd]

omit hK [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem exp_sub_le {a b : ℂ} {C : ℝ} (ha : a.re ≤ C) (hb : b.re ≤ C) : ‖cexp a - cexp b‖ ≤ Real.exp C * ‖a - b‖ :=
  (convex_halfSpace_re_le C).norm_image_sub_le_of_norm_hasDerivWithin_le (f := cexp) (f' := cexp)
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hz) hb ha

omit [FiniteDimensional ℝ W] in
/-- Two pairs `(m, c)` that are close. -/
theorem F_sub_bound {h : W → ℂ} (hh : Good K h) {m' : W →L[ℝ] V →L[ℝ] ℂ} {c' : V →L[ℝ] ℂ} {p : V} {C R : ℝ}
    (hC : ∀ d ∈ K, (m d p + c p).re ≤ C) (hC' : ∀ d ∈ K, (m' d p + c' p).re ≤ C) (hR : ∀ d ∈ K, ‖d‖ ≤ R) :
    ‖F μ m c h p - F μ m' c' h p‖ ≤ Real.exp C * (∫ d, ‖h d‖ ∂μ) * (‖m - m'‖ * R + ‖c - c'‖) * ‖p‖ := by
  have hi : Integrable (fun d => ‖h d‖) μ := (hh.1.continuous.integrable_of_hasCompactSupport (hh.compact hK)).norm
  rw [F, F, ← integral_sub (int_mul μ hK hh (cont_exp m c p)) (int_mul μ hK hh (cont_exp m' c' p)), mul_assoc, mul_right_comm,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun d => ?_)
  by_cases hd : d ∈ K
  · rw [← mul_sub, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((exp_sub_le (hC d hd) (hC' d hd)).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)) (norm_nonneg _)
    have e : m d p + c p - (m' d p + c' p) = ((m - m') d + (c - c')) p := by
      simp only [_root_.add_apply, _root_.sub_apply]; ring
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ p).trans (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _))
    gcongr
    exact ((m - m').le_opNorm d).trans (mul_le_mul_of_nonneg_left (hR d hd) (norm_nonneg _))
  · simp [hh.zero hd]

end

end Recon.Param
