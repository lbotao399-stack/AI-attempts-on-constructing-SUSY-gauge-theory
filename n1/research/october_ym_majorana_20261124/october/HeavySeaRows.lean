-- SPDX-License-Identifier: Apache-2.0
import PublicWilson

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators

namespace YM.OctoberReview

/-- The normalized determinant bound is pointwise and applies equally to complex
    insertions. The integration measure can be any finite Wilson probability. -/
theorem probability_weight_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (w : X → ℝ) (f : X → ℂ)
    (ε M : ℝ) (hw : ∀ x, |w x - 1| ≤ ε) (hf : ∀ x, ‖f x‖ ≤ M)
    (hi : Integrable f μ) (hwi : Integrable (fun x => (w x : ℂ) * f x) μ) :
    ‖(∫ x, (w x : ℂ) * f x ∂μ) - ∫ x, f x ∂μ‖ ≤ ε*M := by
  rw [← integral_sub hwi hi]
  have bound := norm_integral_le_of_norm_le_const (μ := μ) (C := ε*M)
    (f := fun x => (w x : ℂ) * f x - f x) (Filter.Eventually.of_forall (fun x => by
      rw [← sub_one_mul, norm_mul]
      have heq : ‖(w x : ℂ) - 1‖ = |w x - 1| := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [heq]
      exact mul_le_mul (hw x) (hf x) (norm_nonneg _) (le_trans (abs_nonneg _) (hw x))))
  simpa using bound

variable {g : YangMills.GaugeGroup} (C : YangMills.WilsonFamily g)

/-- Insert a positive normalized gauge density in the original October finite
    moment. Positivity and normalization are supplied by the massive determinant. -/
def reweightedMoment
    (w : (N p : ℕ) → YangMills.Configuration g (C.period p * C.denominator N) → ℝ)
    (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (x : Fin n → YangMills.Site (C.period p * C.denominator N)) : ℂ :=
  ∫ U, (w N p U : ℂ) * ∏ i, C.insertion N p (v i) (x i) U
    ∂YangMills.wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar

def reweightedSmear
    (w : (N p : ℕ) → YangMills.Configuration g (C.period p * C.denominator N) → ℝ)
    (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : YangMills.WilsonFamily.SeparatedTest n) : ℂ :=
  (C.mesh N : ℂ) ^ (4*n) * ∑ x : Fin n → YangMills.Site (C.period p * C.denominator N),
    t (WithLp.toLp 2 fun i => C.place N p (x i)) * reweightedMoment C w N p v x

/-- Each suitable physical volume keeps its full UV limit, and the original
    thermodynamic extraction keeps the same row. The comparison can depend
    on the test and on the fixed physical volume. -/
theorem reweighted_rows
    (w : (N p : ℕ) → YangMills.Configuration g (C.period p * C.denominator N) → ℝ)
    (o : ℕ → ℕ)
    (corr : {n : ℕ} → (Fin n → C.Token) → YangMills.Points n → ℂ)
    (hc : C.Converges o corr)
    (hw : ∀ (n : ℕ) (v : Fin n → C.Token)
      (t : YangMills.WilsonFamily.SeparatedTest n) (p : ℕ), C.suitable p t →
        Tendsto (fun N => reweightedSmear C w N p v t - C.smear N p v t)
          atTop (𝓝 0)) :
    ∀ (n : ℕ) (v : Fin n → C.Token) (t : YangMills.WilsonFamily.SeparatedTest n),
      (∀ᶠ k : ℕ in atTop, C.suitable (o k) t) ∧ ∃ row : ℕ → ℂ,
        (∀ p, C.suitable p t →
          Tendsto (fun N => reweightedSmear C w N p v t) atTop (𝓝 (row p))) ∧
        Tendsto (fun k => row (o k)) atTop (𝓝 (∫ x, t x * corr v x)) := by
  intro n v t
  obtain ⟨suitable, row, huv, hir⟩ := hc n v t
  refine ⟨suitable, row, fun p hp => ?_, hir⟩
  simpa using (hw n v t p hp).add (huv p hp)

end YM.OctoberReview
#print axioms YM.OctoberReview.probability_weight_error
#print axioms YM.OctoberReview.reweighted_rows
