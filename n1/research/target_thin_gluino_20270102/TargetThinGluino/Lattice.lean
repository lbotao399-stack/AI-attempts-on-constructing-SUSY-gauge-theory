import TargetThinGluino.Physical

/-! Transport a pointwise equality on Wilson support to the original measure. The gauge weight can vanish on a set of positive measure. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

theorem lift (hc : IsCutoff c) (Y V : Links N → Joint N)
    (h : ∀ U, (charge N * dirac U)ᵀ = -(charge N * dirac U) →
      read (charge N) (charge N * dirac U) (Y U) =
      read (charge N) (charge N * dirac U) (V U)) :
    latticeIntegral β c (project Y) = latticeIntegral β c (project V) := by
  apply integral_congr_ae
  filter_upwards with U
  by_cases hw : wilsonWeight β c U = 0
  · rw [hw, Complex.ofReal_zero, zero_mul, zero_mul]
  · change (wilsonWeight β c U : ℂ) *
        berezin (gaussian (charge N * dirac U) * foldAux (charge N) (Y U)) =
      (wilsonWeight β c U : ℂ) *
        berezin (gaussian (charge N * dirac U) * foldAux (charge N) (V U))
    rw [physical_read, physical_read, h U (support_skew hc U hw)]

theorem lattice_word (hc : IsCutoff c)
    (i : Links N → Component N) (P W : Links N → Rows (Component N)) :
    latticeIntegral β c (project fun U =>
      corrected (charge N) (dirac U) (i U) (P U) * product (W U)) =
    latticeIntegral β c (project fun U =>
      parity (P U) • (product (P U) * hit (contact (charge N) (dirac U)) (i U) (W U))) :=
  lift hc _ _ fun _ h => stencil charge_transpose field_square h _ _ _

end
end TargetThinGluino

#print axioms TargetThinGluino.lift
#print axioms TargetThinGluino.lattice_word
