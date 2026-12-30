import XuGap.WardDeflatedPencil

/-!
# The summed update is a scalar response for every nonnegative parameter
-/

noncomputable section
open XuGap.ActualU1PolaritySpectralU01
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

variable [Nonempty I]

theorem shifted_inverse {t : ℝ} (ht : 0 ≤ t) :
    (shifted A t)⁻¹ = spec (frame A) (line (levels A) t)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [shifted_spec,spec_mul _ (frame_unit A)]
  have he : line (levels A) t * (line (levels A) t)⁻¹ = 1 := by
    funext i
    exact mul_inv_cancel₀ (line_pos _ (levels_nonneg A) ht i).ne'
  rw [he,spec_one _ (frame_onto A)]

theorem shifted_trace {t : ℝ} (ht : 0 ≤ t) :
    (Aᴴ * A * (shifted A t)⁻¹).trace =
      (∑ i, levels A i * (line (levels A) t i)⁻¹ : ℝ) := by
  rw [shifted_inverse _ ht,show Aᴴ * A = spec (frame A) (levels A) from spectral A,
    spec_mul _ (frame_unit A),trace_spec]
  rfl

def series (x : I → ℝ) (t : ℝ) := ∏ i, line x t i

theorem response {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, energy (column A i) * series (levels (remove A (column A i))) t =
      series (levels A) t * ∑ i, levels A i * (line (levels A) t i)⁻¹ := by
  apply Complex.ofReal_injective
  have h := sum_gain A t (shifted_unit _ ht)
  simp only [shifted_trace A ht,shifted_det] at h
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,series]
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul] using h

#print axioms XuGap.WardDeflated.shifted_inverse
#print axioms XuGap.WardDeflated.shifted_trace
#print axioms XuGap.WardDeflated.series
#print axioms XuGap.WardDeflated.response

end XuGap.WardDeflated
