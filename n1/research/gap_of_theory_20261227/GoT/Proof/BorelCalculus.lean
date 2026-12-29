import GoT.Compat
import GoT.Stmt.BorelCalculus
import GoT.Stmt.VectorMeasure

/-!
# The Borel functional calculus

A finite sum of integrals `f ↦ ∑ ∫ g_i f dμ_i` with bounded `g_i` is determined by its values on characters
(`Meas.ext`). All identities between the vector measures are therefore checked on characters, where they
are identities for `⟪a, U(x) b⟫`.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace
open Complex MeasureTheory

namespace GoT.BorelCalculus

theorem character_add (x y p : E4) : character (x + y) p = character x p * character y p := by
  unfold character
  rw [← Complex.exp_add]; congr 1
  simp [Fin.sum_univ_three]; ring

theorem character_norm (x p : E4) : ‖character x p‖ = 1 := by
  unfold character; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem character_bdd (x : E4) : BddSymbol (character x) :=
  ⟨by unfold character; fun_prop, 1, fun p => (character_norm x p).le⟩

theorem character_zero : character 0 = fun _ => 1 := funext fun p => by simp [character]

theorem conj_character (x p : E4) : conj (character (-x) p) = character x p := by
  unfold character
  rw [← Complex.exp_conj]; congr 1
  simp [Fin.sum_univ_three]; ring

theorem mul_bdd {f g} (hf : BddSymbol f) (hg : BddSymbol g) : BddSymbol fun p => f p * g p := by
  obtain ⟨a, C, hC⟩ := hf
  obtain ⟨b, D, hD⟩ := hg
  exact ⟨a.mul b, C * D, fun p => by
    rw [norm_mul]; exact mul_le_mul (hC p) (hD p) (norm_nonneg _) ((norm_nonneg _).trans (hC p))⟩

theorem const_bdd (a : ℂ) : BddSymbol fun _ => a := ⟨measurable_const, ‖a‖, fun _ => le_rfl⟩

theorem add_bdd {f g} (hf : BddSymbol f) (hg : BddSymbol g) : BddSymbol fun p => f p + g p := by
  obtain ⟨a, C, hC⟩ := hf
  obtain ⟨b, D, hD⟩ := hg
  exact ⟨a.add b, C + D, fun p => (norm_add_le _ _).trans (add_le_add (hC p) (hD p))⟩

theorem conj_bdd {f} (hf : BddSymbol f) : BddSymbol fun p => conj (f p) :=
  ⟨continuous_conj.measurable.comp hf.1, hf.2.imp fun C h p => by simpa using h p⟩

theorem re_bdd {f} (hf : BddSymbol f) : BddSymbol fun p => ((f p).re : ℂ) :=
  ⟨by have := hf.1; fun_prop, hf.2.imp fun C h p => by
    simpa using (Complex.abs_re_le_norm _).trans (h p)⟩

theorem im_bdd {f} (hf : BddSymbol f) : BddSymbol fun p => ((f p).im : ℂ) :=
  ⟨by have := hf.1; fun_prop, hf.2.imp fun C h p => by
    simpa using (Complex.abs_im_le_norm _).trans (h p)⟩

theorem bdd_integrable {f} (hf : BddSymbol f) (μ : Measure E4) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨a, C, hC⟩ := hf
  exact Integrable.of_bound a.aestronglyMeasurable C (.of_forall hC)

/-- Finite measures with the same integrals of characters are equal. -/
theorem measure_ext {μ ν : Measure E4} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x, ∫ p, character x p ∂μ = ∫ p, character x p ∂ν) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  let x : E4 := (WithLp.equiv 2 _).symm fun i => if i = 0 then t i else -t i
  have e (p : E4) : cexp (⟪p, t⟫_ℝ * I) = character x p := by
    unfold character
    rw [mul_comm]
    congr 3
    simp only [PiLp.inner_apply, Fin.sum_univ_succ (n := 3), x]
    simp [Fin.succ_ne_zero, sub_eq_add_neg]
  simp only [charFun_apply, e]
  exact h x

section real
variable {ι : Type} [Fintype ι] {μ : ι → Measure E4} [∀ i, IsFiniteMeasure (μ i)] {r : ι → E4 → ℝ}

theorem integral_pos (hr : ∀ i, BddSymbol fun p => (r i p : ℂ)) {f} (hf : BddSymbol f) :
    ∫ p, f p ∂(∑ i, (μ i).withDensity fun p => ENNReal.ofReal (r i p)) =
      ∑ i, ∫ p, ((max (r i p) 0 : ℝ) : ℂ) * f p ∂μ i := by
  have m (i) : Measurable (r i) := Complex.measurable_re.comp (hr i).1
  have ii (i) : Integrable (r i) (μ i) := by simpa using (bdd_integrable (hr i) (μ i)).re
  have fin (i) : IsFiniteMeasure ((μ i).withDensity fun p => ENNReal.ofReal (r i p)) :=
    isFiniteMeasure_withDensity_ofReal (ii i).2
  rw [integral_finset_sum_measure fun i _ => bdd_integrable hf _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_withDensity_eq_integral_toReal_smul (m i).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp [ENNReal.toReal_ofReal']

theorem real_zero (hr : ∀ i, BddSymbol fun p => (r i p : ℂ))
    (h : ∀ x, ∑ i, ∫ p, (r i p : ℂ) * character x p ∂μ i = 0) {f} (hf : BddSymbol f) :
    ∑ i, ∫ p, (r i p : ℂ) * f p ∂μ i = 0 := by
  have hn (i) : BddSymbol fun p => ((-r i p : ℝ) : ℂ) := by simpa using mul_bdd (const_bdd (-1)) (hr i)
  have ii {s : E4 → ℝ} (i) (hs : BddSymbol fun p => (s p : ℂ)) : Integrable s (μ i) := by
    simpa using (bdd_integrable hs (μ i)).re
  have fin (i) : IsFiniteMeasure ((μ i).withDensity fun p => ENNReal.ofReal (r i p)) :=
    isFiniteMeasure_withDensity_ofReal (ii i (hr i)).2
  have fin' (i) : IsFiniteMeasure ((μ i).withDensity fun p => ENNReal.ofReal (-r i p)) :=
    isFiniteMeasure_withDensity_ofReal (ii i (hn i)).2
  have mb {s : E4 → ℝ} (hs : BddSymbol fun p => (s p : ℂ)) : BddSymbol fun p => ((max (s p) 0 : ℝ) : ℂ) := by
    have m : Measurable s := Complex.measurable_re.comp hs.1
    refine ⟨by fun_prop, hs.2.imp fun C hC p => ?_⟩
    have := hC p
    simp only [norm_real, Real.norm_eq_abs] at this ⊢
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans this) ((abs_nonneg _).trans this)
  have key {g} (hg : BddSymbol g) : ∑ i, ∫ p, (r i p : ℂ) * g p ∂μ i =
      ∫ p, g p ∂(∑ i, (μ i).withDensity fun p => ENNReal.ofReal (r i p)) -
      ∫ p, g p ∂(∑ i, (μ i).withDensity fun p => ENNReal.ofReal (-r i p)) := by
    rw [integral_pos hr hg, integral_pos hn hg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_sub (bdd_integrable (mul_bdd (mb (hr i)) hg) _) (bdd_integrable (mul_bdd (mb (hn i)) hg) _)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [← sub_mul, ← ofReal_sub]
    congr 2
    rcases le_total (r i p) 0 with q | q <;> simp [q]
  have eq := measure_ext (μ := ∑ i, (μ i).withDensity fun p => ENNReal.ofReal (r i p))
    (ν := ∑ i, (μ i).withDensity fun p => ENNReal.ofReal (-r i p)) fun x =>
      sub_eq_zero.mp ((key (character_bdd x)).symm.trans (h x))
  rw [key hf, eq, sub_self]

end real

/-- Functionals `f ↦ ∑ ∫ g_i f dμ_i`. -/
def Meas (Φ : (E4 → ℂ) → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (μ : ι → Measure E4) (g : ι → E4 → ℂ), (∀ i, IsFiniteMeasure (μ i)) ∧
    (∀ i, BddSymbol (g i)) ∧ ∀ f, BddSymbol f → Φ f = ∑ i, ∫ p, g i p * f p ∂μ i

namespace Meas

theorem gen (μ : Measure E4) [IsFiniteMeasure μ] {g} (hg : BddSymbol g) : Meas fun f => ∫ p, g p * f p ∂μ :=
  ⟨Unit, inferInstance, fun _ => μ, fun _ => g, fun _ => inferInstance, fun _ => hg, fun f _ => by simp⟩

theorem base (μ : Measure E4) [IsFiniteMeasure μ] : Meas fun f => ∫ p, f p ∂μ := by
  simpa using gen μ (const_bdd 1)

theorem add {Φ Ψ} : Meas Φ → Meas Ψ → Meas fun f => Φ f + Ψ f := by
  rintro ⟨ι, _, μ, g, a, b, c⟩ ⟨κ, _, ν, h, a', b', c'⟩
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim μ ν, Sum.elim g h, by rintro (i | i) <;> simp [a, a'],
    by rintro (i | i) <;> simp [b, b'], fun f hf => by simp [c f hf, c' f hf]⟩

theorem smul (z : ℂ) {Φ} : Meas Φ → Meas fun f => z * Φ f := by
  rintro ⟨ι, _, μ, g, a, b, c⟩
  refine ⟨ι, inferInstance, μ, fun i p => z * g i p, a, fun i => mul_bdd (const_bdd z) (b i), fun f hf => ?_⟩
  simp only [c f hf, Finset.mul_sum, mul_assoc, integral_const_mul]

theorem zero {Φ} (m : Meas Φ) (h : ∀ x, Φ (character x) = 0) {f} (hf : BddSymbol f) : Φ f = 0 := by
  obtain ⟨ι, _, μ, g, a, b, c⟩ := m
  have h1 (x) : ∑ i, ∫ p, g i p * character x p ∂μ i = 0 := by rw [← c _ (character_bdd x), h]
  have h2 (x) : ∑ i, ∫ p, conj (g i p) * character x p ∂μ i = 0 := by
    have := congrArg conj (h1 (-x))
    simpa only [map_sum, ← integral_conj, map_mul, conj_character, map_zero] using this
  have I1 (i) {k} (hk : BddSymbol k) := bdd_integrable (mul_bdd (b i) hk) (μ i)
  have I2 (i) {k} (hk : BddSymbol k) := bdd_integrable (mul_bdd (conj_bdd (b i)) hk) (μ i)
  have re := real_zero (μ := μ) (r := fun i p => (g i p).re) (fun i => re_bdd (b i)) (fun x => by
    have : ∀ i, ∫ p, ((g i p).re : ℂ) * character x p ∂μ i = (1 / 2) * (∫ p, g i p * character x p ∂μ i +
        ∫ p, conj (g i p) * character x p ∂μ i) := fun i => by
      rw [← integral_add (I1 i (character_bdd x)) (I2 i (character_bdd x)), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [Complex.re_eq_add_conj]; ring
    simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]; simp) hf
  have im := real_zero (μ := μ) (r := fun i p => (g i p).im) (fun i => im_bdd (b i)) (fun x => by
    have : ∀ i, ∫ p, ((g i p).im : ℂ) * character x p ∂μ i = (1 / (2 * I)) * (∫ p, g i p * character x p ∂μ i -
        ∫ p, conj (g i p) * character x p ∂μ i) := fun i => by
      rw [← integral_sub (I1 i (character_bdd x)) (I2 i (character_bdd x)), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [Complex.im_eq_sub_conj]; ring
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2]; simp) hf
  have : ∀ i, ∫ p, g i p * f p ∂μ i = ∫ p, ((g i p).re : ℂ) * f p ∂μ i + I * ∫ p, ((g i p).im : ℂ) * f p ∂μ i :=
    fun i => by
      rw [← integral_const_mul, ← integral_add (bdd_integrable (mul_bdd (re_bdd (b i)) hf) _)
        ((bdd_integrable (mul_bdd (im_bdd (b i)) hf) _).const_mul I)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp only
      conv_lhs => rw [← Complex.re_add_im (g i p)]
      ring
  rw [c f hf]
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, re, im]; simp

/-- Two such functionals agree if they agree on characters. -/
theorem ext {Φ Ψ} (m : Meas Φ) (n : Meas Ψ) (h : ∀ x, Φ (character x) = Ψ (character x)) {f}
    (hf : BddSymbol f) : Φ f = Ψ f := by
  have := (m.add (n.smul (-1))).zero (fun x => by simp [h]) hf
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using this)

end Meas

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Operators with the same quadratic form are equal. -/
theorem op_ext {S T : H →L[ℂ] H} (h : ∀ v, ⟪v, S v⟫_ℂ = ⟪v, T v⟫_ℂ) : S = T := by
  have : ((S - T : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 := by
    refine (inner_map_self_eq_zero _).mp fun v => ?_
    rw [← inner_conj_symm]
    simp [inner_sub_right, h]
  exact sub_eq_zero.mp (ContinuousLinearMap.coe_injective this)

/-- The form of `f`, by polarization. -/
def B (μ : H → Measure E4) (f : E4 → ℂ) (a b : H) : ℂ :=
  (1 / 4) * (∫ p, f p ∂μ (a + b) + (-1) * ∫ p, f p ∂μ (a + (-1 : ℂ) • b) +
    (-I) * ∫ p, f p ∂μ (a + I • b) + I * ∫ p, f p ∂μ (a + (-I) • b))

section
variable {U : PoincareRep H} {μ : H → Measure E4} (fin : ∀ v, IsFiniteMeasure (μ v))
  (ch : ∀ v x, ⟪v, U.trans x v⟫_ℂ = ∫ p, character x p ∂μ v)

include fin in
theorem B_meas (a b : H) : Meas fun f => B μ f a b :=
  Meas.smul _ (((Meas.base _).add ((Meas.base _).smul _)).add ((Meas.base _).smul _) |>.add
    ((Meas.base _).smul _))

include ch in
theorem B_char (x : E4) (a b : H) : B μ (character x) a b = ⟪a, U.trans x b⟫_ℂ := by
  unfold B
  simp only [← ch, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    map_neg, map_one, conj_I]
  linear_combination (-(1 / 2) * ⟪a, U.trans x b⟫_ℂ + (1 / 2) * ⟪b, U.trans x a⟫_ℂ) * I_sq

include fin ch in
theorem B_self {f} (hf : BddSymbol f) (v : H) : B μ f v v = ∫ p, f p ∂μ v :=
  Meas.ext (B_meas fin v v) (Meas.base _) (fun x => by rw [B_char ch, ch]) hf

include fin ch in
theorem B_add {f} (hf : BddSymbol f) (a b c : H) : B μ f a (b + c) = B μ f a b + B μ f a c :=
  Meas.ext (B_meas fin _ _) ((B_meas fin a b).add (B_meas fin a c))
    (fun x => by simp only [B_char ch, map_add, inner_add_right]) hf

include fin ch in
theorem B_smul {f} (hf : BddSymbol f) (z : ℂ) (a b : H) : B μ f a (z • b) = z * B μ f a b :=
  Meas.ext (B_meas fin _ _) ((B_meas fin a b).smul z)
    (fun x => by simp only [B_char ch, map_smul, inner_smul_right]) hf

include fin ch in
theorem B_add' {f} (hf : BddSymbol f) (a b c : H) : B μ f (a + b) c = B μ f a c + B μ f b c :=
  Meas.ext (B_meas fin _ _) ((B_meas fin a c).add (B_meas fin b c))
    (fun x => by simp only [B_char ch, inner_add_left]) hf

include fin ch in
theorem B_smul' {f} (hf : BddSymbol f) (z : ℂ) (a b : H) : B μ f (z • a) b = conj z * B μ f a b :=
  Meas.ext (B_meas fin _ _) ((B_meas fin a b).smul _)
    (fun x => by simp only [B_char ch, inner_smul_left]) hf

include fin ch in
theorem mass (v : H) : (μ v).real Set.univ = ‖v‖ ^ 2 := by
  have := fin v
  have h := ch v 0
  have z : U.trans 0 v = v := by
    have := U.trans_add 0 0 v
    rw [add_zero] at this
    exact ((U.trans 0).injective this).symm
  rw [character_zero, z, inner_self_eq_norm_sq_to_K] at h
  simp only [integral_const, real_smul, mul_one] at h
  exact Complex.ofReal_injective (by push_cast; exact h.symm)

include fin ch in
theorem Q_le {f : E4 → ℂ} {C : ℝ} (hC : ∀ p, ‖f p‖ ≤ C) (v : H) : ‖∫ p, f p ∂μ v‖ ≤ C * ‖v‖ ^ 2 := by
  have := fin v
  rw [← mass fin ch v]
  exact norm_integral_le_of_norm_le_const (.of_forall hC)

include fin ch in
theorem B_le {f} (hf : BddSymbol f) {C : ℝ} (hC : ∀ p, ‖f p‖ ≤ C) (a b : H) :
    ‖B μ f a b‖ ≤ 4 * C * ‖a‖ * ‖b‖ := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have q (z : ℂ) (hz : ‖z‖ = 1) (a b : H) : ‖∫ p, f p ∂μ (a + z • b)‖ ≤ C * (‖a‖ + ‖b‖) ^ 2 := by
    refine (Q_le fin ch hC _).trans ?_
    gcongr
    exact (norm_add_le _ _).trans (by rw [norm_smul, hz, one_mul])
  have w (a b : H) : ‖B μ f a b‖ ≤ C * (‖a‖ + ‖b‖) ^ 2 := by
    unfold B
    have h1 := q 1 (by simp) a b
    rw [one_smul] at h1
    have h2 := q (-1) (by simp) a b
    have h3 := q I (by simp) a b
    have h4 := q (-I) (by simp) a b
    rw [norm_mul]
    have n : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [n]
    have t := (norm_add_le (∫ p, f p ∂μ (a + b) + (-1) * ∫ p, f p ∂μ (a + (-1 : ℂ) • b) +
      (-I) * ∫ p, f p ∂μ (a + I • b)) (I * ∫ p, f p ∂μ (a + (-I) • b))).trans
      (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
    simp only [norm_mul, norm_neg, norm_one, norm_I, one_mul] at t
    linarith
  rcases eq_or_ne a 0 with rfl | ha
  · have := B_smul' fin ch hf 0 0 b
    simp only [smul_zero, map_zero, zero_mul] at this
    simp [this]
  rcases eq_or_ne b 0 with rfl | hb
  · have := B_smul fin ch hf 0 a 0
    simp only [smul_zero, zero_mul] at this
    simp [this]
  have na := norm_pos_iff.mpr ha
  have nb := norm_pos_iff.mpr hb
  have ea : a = (‖a‖ : ℂ) • ((‖a‖⁻¹ : ℂ) • a) := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast na.ne'), one_smul]
  have eb : b = (‖b‖ : ℂ) • ((‖b‖⁻¹ : ℂ) • b) := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast nb.ne'), one_smul]
  have u := w ((‖a‖⁻¹ : ℂ) • a) ((‖b‖⁻¹ : ℂ) • b)
  have k1 : ‖(‖a‖⁻¹ : ℂ) • a‖ = 1 := by rw [norm_smul]; simp [na.ne']
  have k2 : ‖(‖b‖⁻¹ : ℂ) • b‖ = 1 := by rw [norm_smul]; simp [nb.ne']
  rw [k1, k2] at u
  have e : ‖B μ f a b‖ = ‖a‖ * (‖b‖ * ‖B μ f ((‖a‖⁻¹ : ℂ) • a) ((‖b‖⁻¹ : ℂ) • b)‖) := by
    conv_lhs => rw [ea, eb, B_smul' fin ch hf, B_smul fin ch hf]
    simp
  rw [e]
  calc _ ≤ ‖a‖ * (‖b‖ * (C * (1 + 1) ^ 2)) := by gcongr
    _ = _ := by ring

variable [CompleteSpace H]

include fin ch in
theorem exists_op {f} (hf : BddSymbol f) : ∃ T : H →L[ℂ] H, ∀ a b, ⟪a, T b⟫_ℂ = B μ f a b := by
  obtain ⟨C, hC⟩ := hf.2
  let L : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (B μ f)
    (B_add' fin ch hf) (B_smul' fin ch hf) (B_add fin ch hf) (B_smul fin ch hf)
  let S := InnerProductSpace.continuousLinearMapOfBilin (L.mkContinuous₂ (4 * C) (B_le fin ch hf hC))
  refine ⟨ContinuousLinearMap.adjoint S, fun a b => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

open Classical in
/-- The operator `f(H, P)`. -/
def read (fin : ∀ v, IsFiniteMeasure (μ v)) (ch : ∀ v x, ⟪v, U.trans x v⟫_ℂ = ∫ p, character x p ∂μ v)
    (f : E4 → ℂ) : H →L[ℂ] H :=
  if hf : BddSymbol f then (exists_op fin ch hf).choose else 0

theorem read_B {f} (hf : BddSymbol f) (a b : H) : ⟪a, read fin ch f b⟫_ℂ = B μ f a b := by
  rw [read, dif_pos hf]; exact (exists_op fin ch hf).choose_spec a b

theorem read_self {f} (hf : BddSymbol f) (v : H) : ⟪v, read fin ch f v⟫_ℂ = ∫ p, f p ∂μ v := by
  rw [read_B fin ch hf, B_self fin ch hf]

theorem read_trans (x : E4) (v : H) : read fin ch (character x) v = U.trans x v :=
  ext_inner_left ℂ fun a => by rw [read_B fin ch (character_bdd x), B_char ch]

theorem read_mul {f g} (hf : BddSymbol f) (hg : BddSymbol g) :
    read fin ch (fun p => f p * g p) = read fin ch f * read fin ch g := by
  refine op_ext fun v => ?_
  have := fin v
  rw [read_self fin ch (mul_bdd hf hg), GoT.mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    read_B fin ch hg]
  refine Meas.ext (Meas.gen (μ v) hf) (B_meas fin _ _) (fun x => ?_) hg
  rw [B_char ch, ContinuousLinearMap.adjoint_inner_left, read_B fin ch hf]
  simp only [mul_comm (f _)]
  refine Meas.ext (Meas.gen (μ v) (character_bdd x)) (B_meas fin _ _) (fun y => ?_) hf
  simp only [B_char ch, ← U.trans_add, ch, ← character_add, add_comm x y]

theorem read_star {f} (hf : BddSymbol f) :
    ContinuousLinearMap.adjoint (read fin ch f) = read fin ch fun p => conj (f p) := by
  refine op_ext fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, read_self fin ch hf,
    read_self fin ch (conj_bdd hf), integral_conj]

theorem read_square {f} (hf : BddSymbol f) (v : H) : ‖read fin ch f v‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μ v := by
  have h : ⟪read fin ch f v, read fin ch f v⟫_ℂ = ∫ p, conj (f p) * f p ∂μ v := by
    rw [← ContinuousLinearMap.adjoint_inner_right, read_star fin ch hf, ← GoT.mul_apply_eq_comp,
      ← read_mul fin ch (conj_bdd hf) hf, read_self fin ch (mul_bdd (conj_bdd hf) hf)]
  simp only [conj_mul', ← ofReal_pow] at h
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by push_cast; exact h)

theorem read_bound {f} (hf : BddSymbol f) {C : ℝ} (hC : ∀ p, ‖f p‖ ≤ C) : ‖read fin ch f‖ ≤ C := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ContinuousLinearMap.opNorm_le_bound _ C0 fun v => le_of_sq_le_sq ?_ (by positivity)
  rw [read_square fin ch hf, mul_pow]
  have := Q_le fin ch (f := fun p => ((‖f p‖ ^ 2 : ℝ) : ℂ)) (C := C ^ 2) (fun p => by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hC p) 2) v
  rw [integral_complex_ofReal, norm_real] at this
  exact (le_abs_self _).trans this

end

end GoT.BorelCalculus

open GoT.BorelCalculus in
theorem GoT.Proof.BorelCalculus : GoT.Stmt.VectorMeasure → GoT.Stmt.BorelCalculus := by
  intro VM H _ _ _ U sp
  choose μ fin supp ch using VM H U sp
  exact ⟨{
    read := read fin ch
    μ := μ
    finite := fin
    support := supp
    one := by
      refine op_ext fun v => ?_
      rw [← character_zero, read_trans, ← read_trans fin ch, character_zero, read_self fin ch (const_bdd 1)]
      have := mass fin ch v
      simp [this, inner_self_eq_norm_sq_to_K]
    add := fun f g hf hg => op_ext fun v => by
      have := fin v
      rw [read_self fin ch (add_bdd hf hg), GoT.add_apply, inner_add_right, read_self fin ch hf,
        read_self fin ch hg, integral_add (bdd_integrable hf _) (bdd_integrable hg _)]
    smul := fun c f hf => op_ext fun v => by
      rw [read_self fin ch (mul_bdd (const_bdd c) hf), GoT.smul_apply, inner_smul_right,
        read_self fin ch hf, integral_const_mul]
    mul := fun f g hf hg => read_mul fin ch hf hg
    star := fun f hf v w => by rw [← read_star fin ch hf, ContinuousLinearMap.adjoint_inner_right]
    bound := fun f hf C hC => read_bound fin ch hf hC
    measure := fun f hf v => read_self fin ch hf v
    square := fun f hf v => read_square fin ch hf v
    trans := read_trans fin ch }⟩
