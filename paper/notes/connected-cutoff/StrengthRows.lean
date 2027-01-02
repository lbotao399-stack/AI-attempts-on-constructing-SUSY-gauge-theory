import FieldAdjoint
import StrengthWilson

/-! # Two fermionic rows of the target mixing matrix

The estimate is local in the two sites. No conditions on the other
row sums, and no global uniformity in either site, are required.
-/

namespace Paper.Reflection
open MeasureTheory Occupied
noncomputable section
variable {N : ℕ+}

theorem mixedField_expectation (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (x y : Lattice N) (Z : Matrix Field Field ℂ) (i j : Field) :
    expectation β w (fun U => mixedField Z x U i * mixedField Z y U j) =
      ∑ a, ∑ b, (Z i a * Z j b) *
        expectation β w (fun U => latticeField x U a * latticeField y U b) := by
  let F (a b : Field) (U : GaugeField (N*2)) :=
    (Z i a * Z j b) • (latticeField x U a * latticeField y U b)
  have ht (a b : Field) : Tame (F a b) :=
    Tame.smul measurable_const ⟨_,fun _ => le_rfl⟩
      ((latticeField_tame x a).mul (latticeField_tame y b))
  have he (U : GaugeField (N*2)) :
      mixedField Z x U i * mixedField Z y U j = ∑ a, ∑ b, F a b U := by
    rw [mixedField, mixedField, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm, F]
  rw [funext he, expectation_finite_sum Finset.univ β hw (fun a U => ∑ b, F a b U)
    (fun a => Tame.sum _ (ht a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expectation_finite_sum Finset.univ β hw (F a) (ht a)]
  exact Finset.sum_congr rfl fun b _ => expectation_scalar β w _ _

/-- Weighted two-row estimate for a kernel known only on the strength block. -/
theorem fermionic_rows_bound (K : Field → Field → ℂ) {C : ℝ}
    (hC : ∀ ρ σ α τ υ γ, 4 * ‖K (.strength ρ σ α) (.strength τ υ γ)‖^2 ≤ C)
    (Z : Matrix Field Field ℂ)
    (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)
    (i j : Field) (hi : i.fermionic) (hj : j.fermionic)
    {D : ℝ} (hDi : ∑ a, ‖Z i a‖ ≤ D) (hDj : ∑ b, ‖Z j b‖ ≤ D) :
    4 * ‖∑ a, ∑ b, (Z i a * Z j b) * K a b‖^2 ≤ D^4 * C := by
  have hc : 0 ≤ C := (mul_nonneg (by norm_num) (sq_nonneg _)).trans (hC 0 0 0 0 0 0)
  have hd : 0 ≤ D := (Finset.sum_nonneg fun a _ => norm_nonneg (Z i a)).trans hDi
  have h (a b : Field) :
      ‖(Z i a * Z j b) * K a b‖ ≤ (‖Z i a‖ * ‖Z j b‖) * (Real.sqrt C / 2) := by
    cases a with
    | bilinear u =>
      have hz := hZ i (.bilinear u) (fun h => h.mp hi)
      simp [hz]
    | strength ρ σ α =>
      cases b with
      | bilinear v =>
        have hz := hZ j (.bilinear v) (fun h => h.mp hj)
        simp [hz]
      | strength τ υ γ =>
        rw [norm_mul, norm_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, mul_comm]
        norm_num
        exact hC ρ σ α τ υ γ
  have hb : ‖∑ a, ∑ b, (Z i a * Z j b) * K a b‖ ≤
      D * D * (Real.sqrt C / 2) := by
    calc
      _ ≤ ∑ a, ∑ b, (‖Z i a‖ * ‖Z j b‖) * (Real.sqrt C / 2) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => h a b))
      _ = (∑ a, ‖Z i a‖) * (∑ b, ‖Z j b‖) * (Real.sqrt C / 2) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hDi hDj (Finset.sum_nonneg fun _ _ => norm_nonneg _) hd) (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [mul_pow, div_pow, Real.sq_sqrt hc]
  ring

theorem strength_rows_bound (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (x y : Lattice N) {C : ℝ}
    (hC : ∀ ρ σ α τ υ γ, 4 * ‖expectation β w (fun U =>
      latticeField x U (.strength ρ σ α) * latticeField y U (.strength τ υ γ))‖^2 ≤ C)
    (Z : Matrix Field Field ℂ)
    (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)
    (i j : Field) (hi : i.fermionic) (hj : j.fermionic)
    {D : ℝ} (hDi : ∑ a, ‖Z i a‖ ≤ D) (hDj : ∑ b, ‖Z j b‖ ≤ D) :
    4 * ‖expectation β w (fun U => mixedField Z x U i * mixedField Z y U j)‖^2 ≤ D^4 * C := by
  rw [mixedField_expectation β hw]
  exact fermionic_rows_bound (fun a b => expectation β w
    (fun U => latticeField x U a * latticeField y U b)) hC Z hZ i j hi hj hDi hDj

theorem strength_rows_chiral (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (h : ∀ᵐ U ∂weightLaw (wilsonFamily N β hw),
      ∃ k : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*k)
    (x y : Lattice N) (hd : x ≠ y) {C : ℝ}
    (hC : ∀ u v, ‖expectation β w (fun U =>
      latticeField x U (.bilinear u) * latticeField y U (.bilinear v))‖ ≤ C)
    (Z : Matrix Field Field ℂ)
    (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)
    (i j : Field) (hi : i.fermionic) (hj : j.fermionic)
    {D : ℝ} (hDi : ∑ a, ‖Z i a‖ ≤ D) (hDj : ∑ b, ‖Z j b‖ ≤ D) :
    4 * ‖expectation β w (fun U => mixedField Z x U i * mixedField Z y U j)‖^2 ≤ D^4 * C :=
  strength_rows_bound β hw x y (fun ρ σ α τ υ γ =>
    (strength_expectation_bound β hw h x y hd ρ σ α τ υ γ).trans (hC _ _))
    Z hZ i j hi hj hDi hDj

end
end Paper.Reflection
