import TargetThinGluino.Remove
import Paper.Step03

/-! Work at the original cutoff, with the actual charge matrix, opposite seam and unnormalized zero-mass integral. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

abbrev Links (N : ℕ+) := GaugeField (N * 2)
abbrev Joint (N : ℕ+) := Grass (Component N ⊕ Component N)
abbrev charge (N : ℕ+) : FieldOp N := onSpin chargeConj

def dirac (U : Links N) : FieldOp N := overlap (opposite N) (fermionLinks U)

def project (Y : Links N → Joint N) (U : Links N) : Grassmann N :=
  foldAux (charge N) (Y U)

theorem physical_aux_ne (N : ℕ+) : auxMass (charge N) ≠ 0 :=
  gaussian_ne (field_unit (N := N)) charge_transpose

theorem project_unit (N : ℕ+) : project (fun _ : Links N => 1) = fun _ => 1 :=
  funext fun _ => fold_one (physical_aux_ne N)

theorem physical_read (U : Links N) (Y : Joint N) :
    berezin (gaussian (charge N * dirac U) * foldAux (charge N) Y) =
      (auxMass (charge N))⁻¹ * read (charge N) (charge N * dirac U) Y :=
  reduce _ _ _

theorem support_skew (hc : IsCutoff c) (U : Links N) (h : wilsonWeight β c U ≠ 0) :
    (charge N * dirac U)ᵀ = -(charge N * dirac U) :=
  charge_overlap (opposite N) (fermionLinks U) ((step03.2.2.1 β c hc).1 U h)

end
end TargetThinGluino

#print axioms TargetThinGluino.Links
#print axioms TargetThinGluino.Joint
#print axioms TargetThinGluino.charge
#print axioms TargetThinGluino.dirac
#print axioms TargetThinGluino.project
#print axioms TargetThinGluino.physical_aux_ne
#print axioms TargetThinGluino.project_unit
#print axioms TargetThinGluino.physical_read
#print axioms TargetThinGluino.support_skew
