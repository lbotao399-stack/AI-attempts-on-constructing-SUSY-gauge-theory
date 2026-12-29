import XuGap.Sprint40FullResponse

/-!
# A third, neutral insertion tests the rate of loss

The additional bilinear is a physical field in the lower-bound proof.
It is not added as a transformed coordinate. The test uses one factor
of the spacing, with a bounded coefficient per occupied spin pair.
All estimates also apply to the difference of two mark choices.
-/

namespace XuGap.Sprint40

open Finset Filter Topology

variable {E : Type} [Fintype E]

/-- The finite test in field order. The scalar weights have no
conjugation in the pairing with the Grassmann coefficients. -/
noncomputable def axialTest (a : ℝ) (W U : Matrix E E ℂ) : ℂ :=
  (a : ℂ) * ∑ ij : E × E, W ij.1 ij.2 * U ij.1 ij.2

theorem testDifference (a : ℝ) (W U₁ U₂ : Matrix E E ℂ) :
    axialTest a W (U₁ - U₂) = axialTest a W U₁ - axialTest a W U₂ := by
  simp only [axialTest, Matrix.sub_apply, mul_sub, sum_sub_distrib]

theorem inverseDifference [DecidableEq E] (A B U₁ U₂ V₁ V₂ : Matrix E E ℂ)
    (h₁ : B * U₁ + V₁ * A = 0) (h₂ : B * U₂ + V₂ * A = 0) :
    B * (U₁ - U₂) + (V₁ - V₂) * A = 0 := by
  rw [mul_sub, sub_mul, sub_add_sub_comm, h₁, h₂, sub_self]

/-- Flatten to all ordered pairs of coordinates, with no division
by the dimension and no Hilbert-space normalization of the weight. -/
theorem testSchwarz (W U : Matrix E E ℂ) :
    ‖∑ ij : E × E, W ij.1 ij.2 * U ij.1 ij.2‖ ^ 2 ≤ mass W * mass U := by
  have h := norm_sum_le (univ : Finset (E × E)) (fun ij => W ij.1 ij.2 * U ij.1 ij.2)
  simp only [norm_mul] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (E × E))
    (fun ij => ‖W ij.1 ij.2‖) (fun ij => ‖U ij.1 ij.2‖)
  simpa only [mass, Fintype.sum_prod_type] using cs

theorem testLower (a B : ℝ) (W U : Matrix E E ℂ)
    (hw : a ^ 4 * mass W ≤ B) :
    a ^ 2 * ‖axialTest a W U‖ ^ 2 ≤ B * mass U := by
  unfold axialTest
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← mul_assoc, ← pow_add]
  apply (mul_le_mul_of_nonneg_left (testSchwarz W U) (by positivity : 0 ≤ a ^ 4)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- A lower bound alongside fullMassBound for a pair with a nonzero
bilinear test, or the difference of two such pairs. -/
theorem sharpLower (a B c : ℝ) (W U : Matrix E E ℂ)
    (hB : 0 < B) (hw : a ^ 4 * mass W ≤ B)
    (hc : c ≤ ‖axialTest a W U‖ ^ 2) :
    (c / B) * a ^ 2 ≤ mass U := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm c, mul_comm (mass U)]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg a)).trans (testLower a B W U hw)

/-- Use the same matrix-valued input space for two different mark
choices at each cutoff. The readout is allowed to depend on the
cutoff. It cannot have a common modulus linear at these two inputs. -/
theorem noStablePair {J : ℕ → Type} [∀ n, Fintype (J n)]
    (U V : ∀ n, Matrix (J n) (J n) ℂ) (read : ∀ n, Matrix (J n) (J n) ℂ → ℂ)
    (x y : ℂ) (hxy : x ≠ y)
    (hx : Tendsto (fun n => read n (U n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => read n (V n)) atTop (𝓝 y))
    (h : Tendsto (fun n => mass (U n - V n)) atTop (𝓝 0)) :
    ¬ ∃ L : ℝ, ∀ᶠ n in atTop,
      ‖read n (U n) - read n (V n)‖ ^ 2 ≤ L ^ 2 * mass (U n - V n) := by
  rintro ⟨L, hL⟩
  have hzero := h.const_mul (L ^ 2)
  rw [mul_zero] at hzero
  have e := le_of_tendsto_of_tendsto ((hx.sub hy).norm.pow 2) hzero hL
  exact (not_lt.mpr e) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2)

end XuGap.Sprint40

#print axioms XuGap.Sprint40.testDifference
#print axioms XuGap.Sprint40.inverseDifference
#print axioms XuGap.Sprint40.testSchwarz
#print axioms XuGap.Sprint40.testLower
#print axioms XuGap.Sprint40.sharpLower
#print axioms XuGap.Sprint40.noStablePair
