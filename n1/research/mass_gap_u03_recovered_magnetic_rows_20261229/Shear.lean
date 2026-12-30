import BandData
import OccupiedVolume

/-! The displacement is orthogonal to every occupied vector. Keep the resulting square. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped InnerProductSpace
open Finset Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op)
open XuGap.ActualMagneticGraphBound
variable {n m : ℕ} [NeZero n] {U : Config n} {B D : ℝ} {d : Band U B}
variable {Z : Reading d m}
theorem shear_bound (d : Band U B) (v : Fields n) :
    ‖onFields d.C₀ v‖ ≤ d.b * ‖v‖ := by
  have row (i) : (∑ j, ‖d.C₀ i j‖) ≤ d.b :=
    (sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _) (d.hw i j)).trans (d.hCr i)
  have col (j) : (∑ i, ‖d.C₀ i j‖) ≤ d.b :=
    (sum_le_sum fun i _ => le_mul_of_one_le_left (norm_nonneg _) (d.hw i j)).trans (d.hCc j)
  apply le_of_sq_le_sq _ (mul_nonneg d.hb (norm_nonneg _))
  rw [flatten_norm_sq,flatten_onFields,mul_pow,flatten_norm_sq]
  refine (sum_le_sum (fun i _ => scalar_row d.C₀ (flatten n v) i (row i))).trans ?_
  rw [←mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ d.hb
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

theorem shear_square (d : Band U B) (v : Fields n) (r : v ∈ occupied d.H) :
    ‖onFields (d.H+d.C₀) v‖^2 = ‖v‖^2 + ‖onFields d.C₀ v‖^2 := by
  have h : onFields d.H v = v := by
    obtain ⟨y,rfl⟩ := r
    rw [onFields_mul,d.hh]
  have o : ⟪onFields d.H v,onFields d.C₀ v⟫_ℂ = 0 := by
    rw [onFields_star,d.hH,onFields_mul,d.hc]
    have z : onFields (0 : Op n) v = 0 := by
      apply (flatten n).injective
      rw [flatten_onFields,map_zero,zero_mulVec]
    rw [z,inner_zero_right]
  have e : onFields (d.H+d.C₀) v = onFields d.H v + onFields d.C₀ v := by
    apply (flatten n).injective
    rw [map_add,flatten_onFields,flatten_onFields,flatten_onFields,add_mulVec]
  rw [e,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o,h,sq,sq]

#print axioms XuGap.MagneticGrid.Recovered.shear_bound
#print axioms XuGap.MagneticGrid.Recovered.shear_square

end XuGap.MagneticGrid.Recovered
end
