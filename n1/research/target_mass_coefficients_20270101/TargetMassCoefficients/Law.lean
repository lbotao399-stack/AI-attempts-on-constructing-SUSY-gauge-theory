import TargetMassCoefficients.Cofactor

/-! Two literal ordered slots under the actual doubled Wilson weight, with the same normalization as every jet. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

def law (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) :
    Grassmann N →ₗ[ℂ] ℂ :=
  ((wilsonWeight β c U : ℂ) / vacuumZ N β c) • berezinOn

def raw (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) : FieldOp N :=
  slots (law β c U) (gaussianOn (nativeA U))

def price (β : ℝ) (c : SU2 → ℝ) (j : ℕ) (U : GaugeField (N * 2)) : ℂ :=
  jetDensity β c true j U / vacuumZ N β c

theorem law_vanish (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) (i) (x : Grassmann N) :
    law β c U (Paper.deriv i x) = 0 := by
  rw [law, LinearMap.smul_apply, berezin_deriv, smul_zero]

theorem raw_apply (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2))
    (i j : Component N) :
    raw β c U i j = nativeDensity β c (gluino i * gluino j) U / vacuumZ N β c := by
  change (wilsonWeight β c U : ℂ) / vacuumZ N β c *
      berezin (gaussian (nativeA U) * (gluino i * gluino j)) =
    (wilsonWeight β c U : ℂ) * berezin (gaussian (nativeA U) * (gluino i * gluino j)) /
      vacuumZ N β c
  ring

theorem law_order (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) (j : ℕ) :
    law β c U (gaussianOn (nativeA U) * form (nativeB U true) ^ j) /
      (j.factorial : ℂ) = price β c j U := by
  rw [law, LinearMap.smul_apply, smul_eq_mul]
  change (wilsonWeight β c U : ℂ) / vacuumZ N β c *
      berezinOn (gaussianOn (nativeA U) * form (nativeB U true) ^ j) / (j.factorial : ℂ) =
    (wilsonWeight β c U : ℂ) *
      berezinOn (gaussianOn (nativeA U) * form (nativeB U true) ^ j) /
      (j.factorial : ℂ) / vacuumZ N β c
  ring

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.law
#print axioms TargetMassCoefficients.raw
#print axioms TargetMassCoefficients.price
#print axioms TargetMassCoefficients.law_vanish
#print axioms TargetMassCoefficients.raw_apply
#print axioms TargetMassCoefficients.law_order
