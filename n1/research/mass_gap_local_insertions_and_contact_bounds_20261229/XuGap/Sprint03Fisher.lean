import XuGap.Sprint03Haar

/-! A single positive paired coefficient H against the undivided gauge weight ρ.
The score L may be assigned zero on the collar zeros. Only weighted products
need to be integrable. B is the square root of the inverse coupling. -/
noncomputable section
open MeasureTheory
namespace XuGap.Sprint03
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Motion μ} {H H₁ H₂ ρ ρ₁ ρ₂ L M : Ω → ℝ}

/-- The weighted energy is integrable even if no bare score is integrable. -/
theorem fisher (a : Along X H H₁) (aa : Along X H₁ H₂)
    (b : Along X ρ ρ₁) (bb : Along X ρ₁ ρ₂)
    (h₂ : ∀ x, ρ₂ x = ρ x * (L x ^ 2 + M x))
    (hm : Integrable (fun x => H x * ρ x * M x) μ) :
    Integrable (fun x => H x * ρ x * L x ^ 2) μ ∧
    (∫ x, H x * ρ x * L x ^ 2 ∂μ) =
      (∫ x, H₂ x * ρ x ∂μ) - ∫ x, H x * ρ x * M x ∂μ := by
  have he : (fun x => H x * ρ x * L x ^ 2) =
      (fun x => H x * ρ₂ x - H x * ρ x * M x) := by
    funext x
    rw [h₂]
    ring
  have hd := compact_L1 μ (a.val.mul bb.vel)
  rw [he, integral_sub hd hm, twice a b aa bb]
  exact ⟨hd.sub hm, rfl⟩

/-- No division by H or conditional normalizer. All input prices use one μ. -/
theorem paired_W11 (a : Along X H H₁) (aa : Along X H₁ H₂)
    (b : Along X ρ ρ₁) (bb : Along X ρ₁ ρ₂)
    (h₁ : ∀ x, ρ₁ x = ρ x * L x) (h₂ : ∀ x, ρ₂ x = ρ x * (L x ^ 2 + M x))
    (hp : ∀ x, 0 ≤ H x * ρ x)
    (hm : Integrable (fun x => H x * ρ x * M x) μ)
    {A B : ℝ} (hB : 0 < B)
    (mass : (∫ x, H x * ρ x ∂μ) ≤ A)
    (first : (∫ x, |H₁ x * ρ x| ∂μ) ≤ B * A)
    (second : (∫ x, |H₂ x * ρ x| ∂μ) ≤ B ^ 2 * A)
    (curv : (∫ x, |H x * ρ x * M x| ∂μ) ≤ B ^ 2 * A) :
    (∫ x, H x * ρ x * L x ^ 2 ∂μ) ≤ 2 * B ^ 2 * A ∧
    (∫ x, |H x * ρ₁ x| ∂μ) ≤ 3 / 2 * B * A ∧
    (∫ x, |H₁ x * ρ x + H x * ρ₁ x| ∂μ) ≤ 5 / 2 * B * A := by
  obtain ⟨hi, he⟩ := fisher a aa b bb h₂ hm
  have e : (∫ x, H x * ρ x * L x ^ 2 ∂μ) ≤ 2 * B ^ 2 * A := by
    have p := (abs_le.mp ((abs_integral_le_integral_abs).trans second)).2
    have q := (abs_le.mp ((abs_integral_le_integral_abs).trans curv)).1
    linarith
  have iw := compact_L1 μ (a.val.mul b.val)
  have il := compact_L1 μ (a.val.mul b.vel).abs
  have f : (∫ x, |H x * ρ₁ x| ∂μ) ≤ 3 / 2 * B * A := by
    have bound : (∫ x, (2 * B) * |H x * ρ₁ x| ∂μ) ≤
        ∫ x, B ^ 2 * (H x * ρ x) + H x * ρ x * L x ^ 2 ∂μ := by
      apply integral_mono (il.const_mul _) ((iw.const_mul _).add hi)
      intro x
      simp only [Pi.add_apply, h₁ x, ← mul_assoc (H x), abs_mul, abs_of_nonneg (hp x)]
      have t := mul_nonneg (hp x) (sq_nonneg (B - |L x|))
      nlinarith only [t, congrArg (fun r => H x * ρ x * r) (sq_abs (L x))]
    rw [integral_const_mul, integral_add (iw.const_mul _) hi, integral_const_mul] at bound
    apply le_of_mul_le_mul_left _ hB
    linarith [mul_le_mul_of_nonneg_left mass (sq_nonneg B)]
  refine ⟨e, f, ?_⟩
  have ider := compact_L1 μ (a.vel.mul b.val).abs
  have p : (∫ x, |H₁ x * ρ x + H x * ρ₁ x| ∂μ) ≤
      ∫ x, |H₁ x * ρ x| + |H x * ρ₁ x| ∂μ :=
    integral_mono (compact_L1 μ (a.mul b).vel.abs) (ider.add il)
      (fun x => abs_add_le _ _)
  rw [integral_add ider il] at p
  linarith

end XuGap.Sprint03
#print axioms XuGap.Sprint03.fisher
#print axioms XuGap.Sprint03.paired_W11
