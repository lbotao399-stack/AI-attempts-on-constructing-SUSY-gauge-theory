import TargetThinAnnihilator.CutLetter
import TargetThinAnnihilator.Functional

/-! Physical linear functional on a complete auxiliary and bare word. Normalization of the auxiliary variables is constant in the gauge field. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def fused (β : ℝ) (c : SU2 → ℝ) (U : Links N) : Joint N →ₗ[ℂ] ℂ :=
  ((wilsonWeight β c U : ℂ) * (auxMass (charge N))⁻¹) •
    read (charge N) (charge N * dirac U)

def preRaw (P : List (Component N)) (Y : Joint N) :=
  subst second (word P) * Y

theorem fused_density (Y : Joint N) (U : Links N) :
    fused β c U Y = density β c (fun _ => foldAux (charge N) Y) U := by
  change ((wilsonWeight β c U : ℂ) * (auxMass (charge N))⁻¹) *
    read (charge N) (charge N * dirac U) Y =
    (wilsonWeight β c U : ℂ) * berezin (gaussian (charge N * dirac U) * foldAux (charge N) Y)
  rw [physical_read, mul_assoc]

theorem fused_raw (P : List (Component N)) (U : Links N) :
    fused β c U (preRaw P 1) = density β c (fun _ => word P) U := by
  have h := with_raw (charge N) (charge N * dirac U) 1 (word P)
  rw [fold_one (physical_aux_ne N), one_mul] at h
  change ((wilsonWeight β c U : ℂ) * (auxMass (charge N))⁻¹) *
    read (charge N) (charge N * dirac U) (subst second (word P) * 1) =
    (wilsonWeight β c U : ℂ) * berezinOn (gaussianOn (charge N * dirac U) * word P)
  rw [h, mul_assoc]

theorem fused_integrable (hc : IsCutoff c) (β : ℝ) (Y : Joint N) :
    Integrable (fun U => fused β c U Y) (gaugeMeasure (N*2)) := by
  simp only [fused_density]
  exact density_integrable hc β (tame_const _)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.fused
#print axioms TargetThinAnnihilator.preRaw
#print axioms TargetThinAnnihilator.fused_density
#print axioms TargetThinAnnihilator.fused_raw
#print axioms TargetThinAnnihilator.fused_integrable
