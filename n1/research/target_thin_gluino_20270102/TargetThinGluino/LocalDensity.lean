import TargetThinGluino.JointSlot

/-! Pointwise control in the original measure, before any division. The spectator rows and their supports may depend on the links. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinNull

theorem same_density (hc : IsCutoff c) (U : Links N) (i : Component N) (P W : Stencil N) :
    density β c (correction i P W) U = density β c (survivor i P W) U := by
  by_cases hw : wilsonWeight β c U = 0
  · simp only [density, hw, Complex.ofReal_zero, zero_mul]
  apply congrArg (fun z : ℂ => (wilsonWeight β c U : ℂ) * z)
  change berezin (gaussian (charge N * dirac U) *
      foldAux (charge N) (corrected (charge N) (dirac U) i (atField P U) * product (atField W U))) =
    berezin (gaussian (charge N * dirac U) * foldAux (charge N)
      (parity (atField P U) • (product (atField P U) *
        hit (contact (charge N) (dirac U)) i (atField W U))))
  rw [physical_read, physical_read, stencil charge_transpose field_square (support_skew hc U hw)]

def distant (i : Component N) (W : Stencil N) (U : Links N) (r : ℕ) : Prop :=
  ∀ u ∈ W, ∀ j, u U j ≠ 0 → r ≤ distance i.1 j.1

theorem slot_bound (hc : IsCutoff c) (U : Links N) (hw : wilsonWeight β c U ≠ 0)
    (i : Component N) (P W : Stencil N) {r : ℕ} (hd : distant i W U r) (j : Component N) :
    ‖contact (charge N) (dirac U) i j * density β c (bySlot P W j) U‖ ≤
      penalty r * ‖density β c (bySlot P W j) U‖ := by
  by_cases h : r ≤ distance i.1 j.1
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((contact_decay hc U hw i j).trans (penalty_anti h))
      (norm_nonneg _)
  · have z : erase j (atField W U) = 0 := by
      apply far_zero
      intro u hu
      by_contra ne
      exact h (hd u hu j ne)
    simp only [density, bySlot, project, z, mul_zero, map_zero, norm_zero, le_refl]

theorem point_bound (hc : IsCutoff c) (U : Links N) (i : Component N) (P W : Stencil N)
    {r : ℕ} (hd : wilsonWeight β c U ≠ 0 → distant i W U r) :
    ‖density β c (correction i P W) U‖ ≤
      penalty r * ∑ j, ‖density β c (bySlot P W j) U‖ := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [density, hw]
  rw [same_density hc, slots, norm_mul, parity, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => slot_bound hc U hw i P W (hd hw) j)

end
end TargetThinGluino

#print axioms TargetThinGluino.same_density
#print axioms TargetThinGluino.distant
#print axioms TargetThinGluino.slot_bound
#print axioms TargetThinGluino.point_bound
