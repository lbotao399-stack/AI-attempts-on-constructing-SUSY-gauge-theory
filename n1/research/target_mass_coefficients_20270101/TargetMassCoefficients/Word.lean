import TargetMassCoefficients.CenterBound

/-! The ordered, contact-subtracted word uses the actual target generators, including its diagonal. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

def wick (i j : Component N) : Grassmann N :=
  gluino i * gluino j - onSpin chargeConj i j • (1 : Grassmann N)

def mark (L : FieldOp N) : Grassmann N :=
  ∑ i, ∑ j, L i j • wick i j

theorem wick_value (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2))
    (i j : Component N) :
    nativeDensity β c (wick i j) U / vacuumZ N β c = centered β c U i j := by
  rw [centered, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, raw_apply,
    wick, price, jetDensity, nativeDensity, nativeDensity]
  simp only [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, nativeA]
  ring

theorem mark_value (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) (L : FieldOp N) :
    nativeDensity β c (mark L) U / vacuumZ N β c =
      ∑ i, ∑ j, L i j * centered β c U i j := by
  simp only [← wick_value, mark, nativeDensity, Finset.mul_sum, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem mark_sum (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N * 2)) (L : FieldOp N) :
    nativeDensity β c (mark L) U =
      ∑ i, ∑ j, L i j * nativeDensity β c (wick i j) U := by
  simp only [mark, nativeDensity, Finset.mul_sum, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.wick
#print axioms TargetMassCoefficients.mark
#print axioms TargetMassCoefficients.wick_value
#print axioms TargetMassCoefficients.mark_value
#print axioms TargetMassCoefficients.mark_sum
