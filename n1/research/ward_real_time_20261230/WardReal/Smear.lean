import RealFlux.Leaf

/-! # From a bound for each time to the integrals over two points -/

noncomputable section

open scoped Topology ContDiff SchwartzMap
open MeasureTheory Filter Set Function Complex GoT LatticeGap
open RealFlux (X3 Pt e4 e4L e4_continuous e4_preserving)

namespace WardReal

variable {f h : Test} {η : ℝ → ℂ} {χ : X3 → ℂ}

theorem weight_integrable {f h : Test} (cf : HasCompactSupport f) (ch : HasCompactSupport h) {Φ : E4 → E4 → ℂ} (cΦ : Continuous (uncurry Φ)) :
    Integrable (fun q : E4 × E4 => f q.1 * h q.2 * Φ q.1 q.2) (volume.prod volume) := by
  refine Continuous.integrable_of_hasCompactSupport (((f.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)).mul cΦ) ?_
  refine HasCompactSupport.intro (cf.isCompact.prod ch.isCompact) fun q hq => ?_
  by_cases a : q.1 ∈ tsupport f
  · have b : q.2 ∉ tsupport h := fun b => hq ⟨a, b⟩
    simp [image_eq_zero_of_nmem_tsupport b]
  · simp [image_eq_zero_of_nmem_tsupport a]

/-- The integral over the points of `f` in time and space. -/
theorem split_time (cf : HasCompactSupport f) (sp : ∀ p : Pt, f (e4 p) = η p.1 * χ p.2) {F : E4 → ℂ} (cF : Continuous F) :
    Integrable (fun t => η t * ∫ x, χ x * F (e4 (t, x))) ∧ ∫ x, f x * F x = ∫ t, η t * ∫ x, χ x * F (e4 (t, x)) := by
  have i : Integrable (fun p : ℝ × X3 => f (e4 p) * F (e4 p)) (volume.prod volume) :=
    Continuous.integrable_of_hasCompactSupport ((f.continuous.comp e4_continuous).mul (cF.comp e4_continuous))
      (cf.comp_homeomorph e4L.toHomeomorph).mul_right
  have e (t : ℝ) : ∫ x, f (e4 (t, x)) * F (e4 (t, x)) = η t * ∫ x, χ x * F (e4 (t, x)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [sp, mul_assoc])
  refine ⟨i.integral_prod_left.congr (Eventually.of_forall e), ?_⟩
  rw [← e4_preserving.integral_comp e4L.toHomeomorph.measurableEmbedding fun x => f x * F x]
  refine (integral_prod _ i).trans ?_
  exact integral_congr_ae (Eventually.of_forall e)

/-- **The estimate for the integrals.** -/
theorem smear_close (cf : HasCompactSupport f) (ch : HasCompactSupport h) (sp : ∀ p : Pt, f (e4 p) = η p.1 * χ p.2) (cη : Continuous η) {τ : ℝ}
    (out : ∀ t, τ < |t| → η t = 0) (oη : ∫ t, η t = 1) {Φ₁ Φ₂ : E4 → E4 → ℂ} (c1 : Continuous (uncurry Φ₁)) (c2 : Continuous (uncurry Φ₂)) {Ψ : E4 → ℂ}
    (cΨ : Continuous Ψ) {c : ℝ}
    (bd : ∀ y ∈ tsupport h, ∀ t, |t| ≤ τ → ‖(∫ x, χ x * Φ₁ (e4 (t, x)) y) - (∫ x, χ x * Φ₂ (e4 (t, x)) y) - Ψ y‖ ≤ c) :
    ‖(∫ x, ∫ y, f x * h y * Φ₁ x y) - (∫ y, ∫ x, h y * f x * Φ₂ x y) - ∫ y, h y * Ψ y‖ ≤ (∫ y, ‖h y‖) * ((∫ t, ‖η t‖) * c) := by
  have sη : HasCompactSupport η := HasCompactSupport.intro (isCompact_Icc (a := -τ) (b := τ)) fun t ht => out t (not_le.1 fun q => ht (abs_le.1 q))
  have iη : Integrable η := cη.integrable_of_hasCompactSupport sη
  have i1 := weight_integrable cf ch c1
  have i2 := weight_integrable cf ch c2
  have i3 : Integrable fun y => h y * Ψ y := (h.continuous.mul cΨ).integrable_of_hasCompactSupport ch.mul_right
  have sw : ∫ x, ∫ y, f x * h y * Φ₁ x y = ∫ y, ∫ x, f x * h y * Φ₁ x y := integral_integral_swap i1
  have e2 : ∀ y, ∫ x, h y * f x * Φ₂ x y = ∫ x, f x * h y * Φ₂ x y := fun y => by simp only [mul_comm (h y)]
  have j1 : Integrable fun y => ∫ x, f x * h y * Φ₁ x y := i1.integral_prod_right
  have j2 : Integrable fun y => ∫ x, f x * h y * Φ₂ x y := i2.integral_prod_right
  rw [sw]
  simp only [e2]
  have j12 : Integrable fun y => (∫ x, f x * h y * Φ₁ x y) - ∫ x, f x * h y * Φ₂ x y := j1.sub j2
  rw [← integral_sub j1 j2, ← integral_sub j12 i3]
  -- one point `y`
  have inner (y : E4) : (∫ x, f x * h y * Φ₁ x y) - (∫ x, f x * h y * Φ₂ x y) - h y * Ψ y =
      h y * ∫ t, η t * ((∫ x, χ x * Φ₁ (e4 (t, x)) y) - (∫ x, χ x * Φ₂ (e4 (t, x)) y) - Ψ y) := by
    have a1 := split_time cf sp (F := fun x => Φ₁ x y) (c1.comp (by fun_prop : Continuous fun x : E4 => (x, y)))
    have a2 := split_time cf sp (F := fun x => Φ₂ x y) (c2.comp (by fun_prop : Continuous fun x : E4 => (x, y)))
    have p (Φ : E4 → E4 → ℂ) : ∫ x, f x * h y * Φ x y = h y * ∫ x, f x * Φ x y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    have iΨ : Integrable fun t => η t * Ψ y := iη.mul_const _
    have oΨ : ∫ t, η t * Ψ y = Ψ y := by rw [integral_mul_const, oη, one_mul]
    rw [p, p, a1.2, a2.2]
    simp only [mul_sub]
    have a12 : Integrable fun t => η t * (∫ x, χ x * Φ₁ (e4 (t, x)) y) - η t * ∫ x, χ x * Φ₂ (e4 (t, x)) y := a1.1.sub a2.1
    rw [integral_sub a12 iΨ, integral_sub a1.1 a2.1, oΨ]
    ring
  simp only [inner]
  have b1 (y : E4) (hy : y ∈ tsupport h) : ‖∫ t, η t * ((∫ x, χ x * Φ₁ (e4 (t, x)) y) - (∫ x, χ x * Φ₂ (e4 (t, x)) y) - Ψ y)‖ ≤ (∫ t, ‖η t‖) * c := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (iη.norm.mul_const _) (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    by_cases ht : |t| ≤ τ
    · exact mul_le_mul_of_nonneg_left (bd y hy t ht) (norm_nonneg _)
    · simp [out t (not_le.1 ht)]
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h.continuous.integrable_of_hasCompactSupport ch).norm.mul_const _) (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  by_cases hy : y ∈ tsupport h
  · exact mul_le_mul_of_nonneg_left (b1 y hy) (norm_nonneg _)
  · simp [image_eq_zero_of_nmem_tsupport hy]

end WardReal
