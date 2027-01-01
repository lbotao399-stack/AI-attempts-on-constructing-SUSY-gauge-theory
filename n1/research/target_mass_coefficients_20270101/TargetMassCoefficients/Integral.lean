import TargetMassCoefficients.Tangent

/-! The event estimate applies to any measure dominated by the original fine-field measure. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section

/-- A version of the square-root estimate with a linear remainder. -/
theorem aggregate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ}
    (ia : Integrable a μ) (ib : Integrable b μ) (ic : Integrable c μ)
    (ha : ∀ u, 0 ≤ a u) (hb : ∀ u, 0 ≤ b u) (hc : ∀ u, 0 ≤ c u) :
    let y := fun u => √(a u * b u + 2 * c u ^ 2)
    Integrable y μ ∧ (∫ u, y u ∂μ) ≤
      √((∫ u, a u ∂μ) * ∫ u, b u ∂μ) + Real.sqrt 2 * ∫ u, c u ∂μ := by
  intro y
  have hy : AEStronglyMeasurable y μ := Real.continuous_sqrt.comp_aestronglyMeasurable
    ((ia.aestronglyMeasurable.mul ib.aestronglyMeasurable).add
      (aestronglyMeasurable_const.mul (ic.aestronglyMeasurable.pow 2)))
  have h := ic.const_mul (Real.sqrt 2)
  have iy : Integrable y μ := by
    apply ((ia.add ib).add (h.const_mul 2)).mono' hy
    filter_upwards [] with u
    rw [Real.norm_of_nonneg (show 0 ≤ y u from Real.sqrt_nonneg _)]
    have t := tangent (ha u) (hb u) (hc u) (show (0 : ℝ) ≤ 1 by norm_num)
    change y u ≤ a u + b u + 2 * (Real.sqrt 2 * c u)
    have h0 : 0 ≤ y u := Real.sqrt_nonneg _
    dsimp only [y] at h0 ⊢
    linarith
  refine ⟨iy, sub_le_iff_le_add.mp (envelope (integral_nonneg ha) (integral_nonneg hb) ?_)⟩
  intro t ht
  have k := integral_mono (iy.const_mul (2*t))
    (((ia.const_mul (t ^ 2)).add ib).add (h.const_mul (2*t)))
    (show ∀ u, 2*t*y u ≤ t^2*a u + b u + 2*t*(Real.sqrt 2*c u) from
      fun u => tangent (ha u) (hb u) (hc u) ht)
  rw [integral_add' ((ia.const_mul (t^2)).add ib) (h.const_mul (2*t)),
    integral_add' (ia.const_mul (t^2)) ib] at k
  simp only [integral_const_mul] at k
  linarith

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.aggregate
