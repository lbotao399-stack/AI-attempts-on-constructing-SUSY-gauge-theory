import TargetReconstruction.Rotation.Rate

/-! # Symmetrization of the two spectral measures of an axis -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

def lap (R r : ℝ) (i : Fin 4) (q : Space) := Real.exp (-(r-R) * q i)

def wave (R r t : ℝ) (i j : Fin 4) (q : Space) :=
  (lap R r i q : ℂ) * cos (↑(t * q j : ℝ))

def pair (F : Space → ℂ) (x y : Space) := (F (x+y) + F (x + -y))/2

def sumPair (F : Space → ℂ) (x y : Space) := pair F x y + pair F (-x) y

lemma swap (F : Space → ℂ) (x y : Space) : sumPair F x y = sumPair F y x := by
  unfold sumPair pair
  simp only [add_comm y x, add_comm y (-x), add_comm (-y) x, add_comm (-y) (-x)]
  ring

structure Law (F : Space → ℂ) (χ : Fin 4 → ℝ) (R : ℝ) (i : Fin 4) where
  m : Measure Space
  finite : IsFiniteMeasure m
  cone : ∀ᵐ q ∂m, q ∈ ConeAt i
  value : ∀ j, j ≠ i → ∀ r t : ℝ, R ≤ r →
    χ i * sumPair F (r • axis i) (t • axis j) = ∫ q, wave R r t i j q ∂m
  axisNorm : ∀ r : ℝ, R ≤ r → (∫ q, lap R r i q ∂m) =
    ‖F (r • axis i)‖ + ‖F ((-r) • axis i)‖

attribute [instance] Law.finite

variable {F : Space → ℂ} {χ : Fin 4 → ℝ} {R : ℝ} {i j : Fin 4}

lemma lap_le {q : Space} (hq : q ∈ ConeAt i) {r : ℝ} (hr : R ≤ r) :
    lap R r i q ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq.1)

lemma wave_le {q : Space} (hq : q ∈ ConeAt i) {r : ℝ} (hr : R ≤ r) (t : ℝ) :
    ‖wave R r t i j q‖ ≤ 1 := by
  rw [wave, norm_mul, ← ofReal_cos, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < lap R r i q from Real.exp_pos _)]
  exact mul_le_one₀ (lap_le hq hr) (abs_nonneg _) (Real.abs_cos_le_one _)

lemma wave_int {m : Measure Space} [IsFiniteMeasure m] (h : ∀ᵐ q ∂m, q ∈ ConeAt i)
    {r : ℝ} (hr : R ≤ r) (t : ℝ) : Integrable (wave R r t i j) m := by
  apply (integrable_const (1:ℝ)).mono'
    (by unfold wave lap; fun_prop : Continuous (wave R r t i j)).aestronglyMeasurable
  filter_upwards [h] with q hq using wave_le hq hr t

lemma lap_int {m : Measure Space} [IsFiniteMeasure m] (h : ∀ᵐ q ∂m, q ∈ ConeAt i)
    {r : ℝ} (hr : R ≤ r) : Integrable (lap R r i) m := by
  apply (integrable_const (1:ℝ)).mono'
    (by unfold lap; fun_prop : Continuous (lap R r i)).aestronglyMeasurable
  filter_upwards [h] with q hq
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < lap R r i q from Real.exp_pos _)]
  exact lap_le hq hr

lemma sign_norm (h : ConeFunction F χ R) (i : Fin 4) : ‖(χ i : ℂ)‖ = 1 := by
  rcases h.sign i with e|e <;> simp [e]

private lemma oneSide (h : ConeFunction F χ R) (i : Fin 4) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ m : Measure Space, IsFiniteMeasure m ∧ (∀ᵐ q ∂m, q ∈ ConeAt i) ∧
    (∀ j, j ≠ i → ∀ r t : ℝ, R ≤ r →
      χ i * pair F ((s*r) • axis i) (t • axis j) = ∫ q, wave R r t i j q ∂m) ∧
    ∀ r : ℝ, R ≤ r → (∫ q, lap R r i q ∂m) = ‖F ((s*r) • axis i)‖ := by
  obtain ⟨m,hm,hc,hv⟩ := h.transform i s hs
  have c : ∀ᵐ q ∂m, q ∈ ConeAt i := ae_iff.mpr hc
  refine ⟨m,hm,c,?_,?_⟩
  · intro j hj r t hr
    let f := fun (u : ℝ) (q : Space) => cexp (-(↑((r-R) * q i : ℝ)) + I * (↑(u*q j : ℝ)))
    have eq (u : ℝ) : χ i * F ((s*r) • axis i + u • axis j) = ∫ q, f u q ∂m := by
      have e : s * ((s*r) • axis i + u • axis j) i = r := by
        rcases hs with e|e <;> simp [axis, Ne.symm hj, e]
      rw [hv _ (by rw [e]; exact hr), e]
      apply integral_congr_ae
      filter_upwards with q
      unfold weight f
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)]
      · simp [axis, hj]
      · intro k hk hkj
        have hki := (Finset.mem_erase.mp hk).1
        simp [axis, hki, hkj]
    have hi (u : ℝ) : Integrable (f u) m := by
      apply (integrable_const (1:ℝ)).mono' (by unfold f; fun_prop : Continuous (f u)).aestronglyMeasurable
      filter_upwards [c] with q hq
      simpa [f, norm_exp] using mul_nonneg (sub_nonneg.mpr hr) hq.1
    unfold pair
    rw [← neg_smul, ← mul_div_assoc, mul_add, eq, eq, ← integral_add (hi _) (hi _),
      ← integral_div]
    apply integral_congr_ae
    filter_upwards with q
    simp only [f, wave, lap, ofReal_exp, neg_mul, Complex.cos, ofReal_neg, exp_add]
    ring_nf
  · intro r hr
    have e : s * ((s*r) • axis i) i = r := by rcases hs with e|e <;> simp [axis,e]
    have a : χ i * F ((s*r) • axis i) = ↑(∫ q, lap R r i q ∂m) := by
      rw [hv _ (by rw [e]; exact hr), e, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with q
      have z : ∑ k ∈ Finset.univ.erase i, ((s*r) • axis i) k * q k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hki := (Finset.mem_erase.mp hk).1
        simp [axis, hki]
      rw [weight, z]
      simp [lap]
      congr 1
      ring
    have hn := congrArg norm a
    rw [norm_mul, sign_norm h, one_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg
      (integral_nonneg fun _ => (Real.exp_pos _).le)] at hn
    exact hn.symm

lemma laws (h : ConeFunction F χ R) (i : Fin 4) : Nonempty (Law F χ R i) := by
  obtain ⟨m,hm,c,a,b⟩ := oneSide h i (Or.inl rfl)
  obtain ⟨n,hn,d,e,f⟩ := oneSide h i (Or.inr rfl)
  refine ⟨⟨m+n, inferInstance, ae_add_measure_iff.mpr ⟨c,d⟩, ?_, ?_⟩⟩
  · intro j hj r t hr
    rw [integral_add_measure (wave_int c hr t) (wave_int d hr t), ← a j hj _ _ hr, ← e j hj _ _ hr]
    simp [sumPair, mul_add]
  · intro r hr
    rw [integral_add_measure (lap_int c hr) (lap_int d hr), b r hr, f r hr]
    simp
