import XuGap.Sprint40TranslationDensity

/-!
# Vanishing Euclidean norm versus a nonvanishing mixed pair

The array consists of the signed fine Hessian entries used in the
recovery formula. The measurements are in the unweighted counting norm.
The nonzero limit in the application comes from Original Exchange (1).
-/

namespace XuGap.Sprint40

open Finset Filter Topology

/-- A translated joint bound gives a mesh-volume entry bound with the
three equal color contributions still separated. -/
theorem entryBound (a C : ℝ) (u joint : ℂ)
    (h : 3 * u = (a : ℂ) ^ 4 * joint) (hb : ‖joint‖ ≤ C) :
    ‖u‖ ≤ C / 3 * a ^ 4 := by
  have e := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← abs_pow, abs_of_nonneg (show 0 ≤ a ^ 4 from by positivity)] at e
  have he : (3 : ℝ) * ‖u‖ = a ^ 4 * ‖joint‖ := by simpa using e
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3 from by positivity)
  rw [he]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a ^ 4)).trans_eq (by ring)

/-- The natural support has at most B / cell coordinates. -/
theorem squaredBound {I : Type} (S : Finset I) (u : I → ℂ) (B C cell : ℝ)
    (hv : 0 ≤ cell) (hc : (S.card : ℝ) * cell ≤ B)
    (hu : ∀ i ∈ S, ‖u i‖ ≤ C * cell) :
    ∑ i ∈ S, ‖u i‖ ^ 2 ≤ B * C ^ 2 * cell := by
  calc
    _ ≤ ∑ _i ∈ S, (C * cell) ^ 2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hu i hi) 2
    _ = ((S.card : ℝ) * cell) * (C ^ 2 * cell) := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ B * (C ^ 2 * cell) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- A nonzero macroscopic limit persists as the counting ℓ² norm goes
to zero. The physical dimension may change at every cutoff. -/
theorem vanishingSquares {I : ℕ → Type} [∀ n, Fintype (I n)]
    (u : ∀ n, I n → ℂ) (B C : ℝ) (cell : ℕ → ℝ)
    (hv : ∀ n, 0 ≤ cell n) (ht : Tendsto cell atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, (Fintype.card (I n) : ℝ) * cell n ≤ B)
    (hu : ∀ᶠ n in atTop, ∀ i, ‖u n i‖ ≤ C * cell n)
    (G : ℂ) (hG : G ≠ 0)
    (hfull : Tendsto (fun n => ∑ i, u n i) atTop (𝓝 G)) :
    Tendsto (fun n => ∑ i, ‖u n i‖ ^ 2) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => ∑ i, u n i) atTop (𝓝 0) := by
  refine ⟨?_, fun hbad => hG (tendsto_nhds_unique hfull hbad)⟩
  have he := ht.const_mul (B * C ^ 2)
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun i _ => sq_nonneg _) ?_ he
  exact (hc.and hu).mono fun n hn =>
    squaredBound univ (u n) B C (cell n) (hv n)
      (by simpa only [card_univ] using hn.1) (fun i _ => hn.2 i)

/-- Any stable linear or nonlinear readout with value zero at the zero
test would have this Lipschitz bound to the origin. -/
theorem noUniformLipschitz {I : ℕ → Type} [∀ n, Fintype (I n)]
    (u : ∀ n, I n → ℂ) (G : ℂ) (hG : G ≠ 0)
    (hfull : Tendsto (fun n => ∑ i, u n i) atTop (𝓝 G))
    (hsq : Tendsto (fun n => ∑ i, ‖u n i‖ ^ 2) atTop (𝓝 0)) :
    ¬ ∃ L : ℝ, ∀ᶠ n in atTop, ‖∑ i, u n i‖ ^ 2 ≤ L ^ 2 * ∑ i, ‖u n i‖ ^ 2 := by
  rintro ⟨L, hL⟩
  have hzero := hsq.const_mul (L ^ 2)
  rw [mul_zero] at hzero
  have h := le_of_tendsto_of_tendsto (hfull.norm.pow 2) hzero hL
  exact (not_lt.mpr h) (pow_pos (norm_pos_iff.mpr hG) 2)

end XuGap.Sprint40

#print axioms XuGap.Sprint40.entryBound
#print axioms XuGap.Sprint40.squaredBound
#print axioms XuGap.Sprint40.vanishingSquares
#print axioms XuGap.Sprint40.noUniformLipschitz
