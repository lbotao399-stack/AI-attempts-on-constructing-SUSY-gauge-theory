import SeaRows.Variation
import SeaRows.ChiralRow

/-! Quadratic estimates for an arbitrary row, including linear combinations of the two chiral parts. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

include h in
theorem center_row_bound (x : Vec n) :
    m * ‖act (star (center U m)) x‖ ≤ ‖x‖ := by
  by_cases e : ‖act (star (center U m)) x‖ = 0
  · rw [e,mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm e))
  rw [mul_assoc,← pow_two,← real_diagonal h x,← adj_left]
  exact (Complex.re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _))

include h in
theorem power_bound (f : Row n) : power U m f ≤ ‖col f‖ ^ 2 / m := by
  rw [power_eq h,le_div_iff₀' h.2.1,← mul_assoc,← pow_two,← mul_pow,← dual_norm f]
  exact pow_le_pow_left₀ (mul_nonneg h.2.1.le (norm_nonneg _)) (center_row_bound h _) _

include h in
theorem price_sq (f g : Row n) :
    m * variation U (center U m) f g ^ 2 ≤ power U m f * ‖col g‖ ^ 2 := by
  rw [power_eq h,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (variation_nonneg _ _ _ _) (dual_price (energy_center h) f g) _)
    h.2.1.le

include h in
theorem other_end (f g : Row n) :
    variation U (center U m) f g = variation U (center U m) g f := by
  apply Finset.sum_congr rfl
  intro c _
  rw [flip_piece h (energy_center h) (center_charge h) f g c,norm_neg]

#print axioms XuGap.SeaRows.center_row_bound
#print axioms XuGap.SeaRows.power_bound
#print axioms XuGap.SeaRows.price_sq
#print axioms XuGap.SeaRows.other_end

end XuGap.SeaRows
