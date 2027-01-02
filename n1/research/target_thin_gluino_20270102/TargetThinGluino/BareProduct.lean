import TargetThinGluino.Lattice
import TargetThinGluino.Separate

/-! A single original expectation with an independently attached spectator. The contact is local in its gluino coordinates even for link-dependent coefficients. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

def insert (i : Links N → Component N) (P : Links N → Rows (Component N))
    (U : Links N) : Grassmann N :=
  foldAux (charge N) (corrected (charge N) (dirac U) (i U) (P U))

def bareHit (i : Links N → Component N) (P : Links N → Rows (Component N))
    (W : Links N → Grassmann N) (U : Links N) : Grassmann N :=
  Complex.I • (foldAux (charge N) (product (P U)) * cutRow (charge N) (i U) (W U))

theorem original_integral (hc : IsCutoff c)
    (i : Links N → Component N) (P : Links N → Rows (Component N))
    (W : Links N → Grassmann N) :
    latticeIntegral β c (insert i P * W) = latticeIntegral β c (bareHit i P W) := by
  apply integral_congr_ae
  filter_upwards with U
  by_cases hw : wilsonWeight β c U = 0
  · rw [hw, Complex.ofReal_zero, zero_mul, zero_mul]
  · apply congrArg (fun z : ℂ => (wilsonWeight β c U : ℂ) * z)
    change berezinOn (gaussianOn (charge N * dirac U) *
        (foldAux (charge N) (corrected (charge N) (dirac U) (i U) (P U)) * W U)) =
      berezinOn (gaussianOn (charge N * dirac U) * (Complex.I •
        (foldAux (charge N) (product (P U)) * cutRow (charge N) (i U) (W U))))
    rw [separate charge_transpose field_square (support_skew hc U hw),
      mul_smul_comm, map_smul, smul_eq_mul]

end
end TargetThinGluino

#print axioms TargetThinGluino.insert
#print axioms TargetThinGluino.bareHit
#print axioms TargetThinGluino.original_integral
