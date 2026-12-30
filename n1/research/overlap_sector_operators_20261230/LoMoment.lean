import VcStatements

/-!
# A two-sided Laplace test at a local maximum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzCorner

theorem support {μ : Measure ℝ} [IsFiniteMeasure μ] {t : ℝ} (h : 0 < t)
    (hp : Integrable (fun s => Real.exp (-2 * t * s)) μ)
    (hn : Integrable (fun s => Real.exp (-2 * -t * s)) μ)
    (p : ∫ s, Real.exp (-2 * t * s) ∂μ ≤ ∫ _ : ℝ, (1:ℝ) ∂μ)
    (n : ∫ s, Real.exp (-2 * -t * s) ∂μ ≤ ∫ _ : ℝ, (1:ℝ) ∂μ) :
    ∀ᵐ s ∂μ, s = 0 := by
  let f := fun s : ℝ => Real.exp (-2 * t * s) + Real.exp (-2 * -t * s) - (1+1)
  have nonneg : 0 ≤ f := by
    intro s
    change (0:ℝ) ≤ Real.exp (-2 * t * s) + Real.exp (-2 * -t * s) - (1+1)
    linarith [Real.add_one_le_exp (-2 * t * s),Real.add_one_le_exp (-2 * -t * s)]
  have one : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const _
  have eq : ∫ s, f s ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg nonneg)
    have calcInt : (∫ s, f s ∂μ) =
        (∫ s, Real.exp (-2*t*s) + Real.exp (-2 * -t * s) ∂μ) -
        (∫ _ : ℝ, (1:ℝ)+1 ∂μ) := integral_sub (hp.add hn) (one.add one)
    rw [calcInt,integral_add hp hn,integral_add one one]
    exact sub_nonpos.mpr (add_le_add p n)
  have e := (integral_eq_zero_iff_of_nonneg nonneg ((hp.add hn).sub (one.add one))).mp eq
  filter_upwards [e] with s hs
  by_cases hzero : s = 0
  · exact hzero
  exfalso
  have d : -2 * t * s ≠ 0 := by positivity
  change Real.exp (-2 * t * s) + Real.exp (-2 * -t * s) - (1+1) = 0 at hs
  linarith [Real.add_one_lt_exp d,Real.add_one_le_exp (-2 * -t * s)]

#print axioms LorentzCorner.support
end LorentzCorner
