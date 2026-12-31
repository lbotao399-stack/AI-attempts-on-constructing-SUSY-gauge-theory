import TargetChargedProduct.Compact
import TargetChargedProduct.Tangent

/-! Cauchy tails from Tangent imply convergence of the complete normalized block. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

def normalizedProduct (A : ℕ → Plane) (β : ℕ → ℝ) (n : ℕ) : Plane :=
  ((β n : ℂ)⁻¹) • steps A 0 n

variable {β m : ℕ → ℝ} {A : ℕ → Plane}

theorem normalized_regular (hb : ∀ i, 0 < β i) (hA : ∀ i, (A i).det ≠ 0) (i : ℕ) :
    (normalizedProduct A β i).det ≠ 0 := by
  rw [normalizedProduct,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hb i).ne')))
    (nonsingular hA _ _)

theorem composition (A : ℕ → Plane) (hb : ∀ i, 0 < β i) (u : Interval) :
    normalizedProduct A β u.last = normalizedProduct A β u.first * corrected A β u := by
  rw [normalizedProduct,normalizedProduct,corrected,split A (Nat.zero_le _) u.ordered,
    smul_mul_assoc,mul_smul_comm,smul_smul,Complex.ofReal_div,div_eq_mul_inv,
    ← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hb u.first).ne'),one_mul]

theorem normalized_limit (hb : ∀ i, 0 < β i) (hm : ∀ i, 0 < m i)
    (hA : ∀ i, (A i).det ≠ 0)
    (cost : Tendsto (drift β m) late (𝓝 0))
    (mix : Tendsto (comparison A m) late (𝓝 1)) :
    ∃ D : Plane, D.det ≠ 0 ∧ Tendsto (normalizedProduct A β) atTop (𝓝 D) :=
  product_limit (normalized_regular hb hA) (composition A hb) (renormalize hb hm cost mix)

#print axioms TargetReconstruction.ShortTest.Charged.normalized_limit

end
end TargetReconstruction.ShortTest.Charged
