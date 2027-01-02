import TargetThinVolume.Cell

/-! The change of the first length scale is fixed before the thin limit. Raising the inverse radius to the number of thin slots therefore costs a single slow factor. -/

namespace TargetThinVolume
noncomputable section
open TargetThinQuotient TargetReconstruction.Cells TargetReconstruction.Cells.Board
open Filter Topology
variable {k m : ℕ} {w A D r U b : ℝ} {X M : ℕ → ℝ}
def constant (k m : ℕ) (w D r U b : ℝ) : ℝ :=
  U * Real.exp b * D ^ degree k w / r ^ m

theorem exact_radius {u x : ℝ} (h : 0 < u) (d : 0 < D) (s : 0 < r) :
    perCell k m w (slow A x)⁻¹ r (u / D) U b =
      constant k m w D r U b * slow (k * A) x * u ^ (-degree k w) := by
  have e : slow (k * A) x = (slow A x) ^ k := by
    rw [slow,slow,mul_assoc,Real.exp_nat_mul]
  rw [perCell,base,constant,e,Real.div_rpow h.le d.le,Real.rpow_neg h.le,inv_pow]
  have f : 0 < slow A x := Real.exp_pos _
  have a := Real.rpow_pos_of_pos h (degree k w)
  have y := Real.rpow_pos_of_pos d (degree k w)
  field_simp

end
end TargetThinVolume

#print axioms TargetThinVolume.constant
#print axioms TargetThinVolume.exact_radius
