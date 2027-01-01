import TargetCenteredSusceptibility.Scalar
import TargetReconstruction.Statements.OneInputs
import Paper.Partition

/-! The sum of the two onsite fields in the original Grassmann algebra. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassTarget
open Paper Matrix MeasureTheory Polynomial
open scoped BigOperators
noncomputable section
variable {N : ℕ+}

/-- The onsite mass before the two scalar subtractions. -/
def localRawMass (x : Lattice N) : Grassmann N :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 3,
    chargeConj a b • (gluino (x,a,c) * gluino (x,b,c))

/-- The two chiral projectors sum to the identity and the scalar terms sum to minus twelve. -/
theorem literalBilinears (x : Lattice N) (U : GaugeField (N*2)) :
    latticeField x U (.bilinear true) + latticeField x U (.bilinear false) =
      localRawMass x - (12 : ℂ) • (1 : Grassmann N) := by
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
      chargeConj * ((1/2 : ℂ) • (1 + (1 : ℂ) • gammaFive))
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
      chargeConj * ((1/2 : ℂ) • (1 + (-1 : ℂ) • gammaFive))
  let SA : Grassmann N := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 3,
    A a b • (gluino (x,a,c) * gluino (x,b,c))
  let SB : Grassmann N := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 3,
    B a b • (gluino (x,a,c) * gluino (x,b,c))
  have hm : A+B=chargeConj := by
    dsimp [A, B]
    rw [← Matrix.mul_add]
    have h : ((1/2 : ℂ) • (1 + (1 : ℂ) • gammaFive) +
               (1/2 : ℂ) • (1 + (-1 : ℂ) • gammaFive)) = 1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h, mul_one]
  have hs : SA+SB=localRawMass x := by
    dsimp [SA,SB,localRawMass]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul, ← Matrix.add_apply, hm]
  change (SA - 6 • (1 : Grassmann N)) + (SB - 6 • (1 : Grassmann N)) =
    localRawMass x - (12 : ℂ) • (1 : Grassmann N)
  calc
    _ = SA+SB-(12 : ℂ) • (1 : Grassmann N) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      push_cast
      module
    _ = _ := by rw [hs]

def localShift (x : Lattice N) (U : GaugeField (N*2)) : Grassmann N :=
  (1/2 : ℂ) • (latticeField x U (.bilinear true) + latticeField x U (.bilinear false))

theorem localShift_eq (x : Lattice N) (U : GaugeField (N*2)) :
    localShift x U = (1/2 : ℂ) • localRawMass x - (6 : ℂ) • (1 : Grassmann N) := by
  rw [localShift,literalBilinears,smul_sub,smul_smul]
  norm_num

/-- The bare mass parameter is dimensionless. Each fermion site contributes half the sum of its bilinears. -/
def shiftedMark (U : GaugeField (N*2)) : Grassmann N :=
  ∑ x : Lattice N, localShift x U

def bareAddMark (N : ℕ+) : Grassmann N :=
  ∑ x : Lattice N, (1/2 : ℂ) • localRawMass x

theorem shiftedMark_eq (U : GaugeField (N*2)) :
    shiftedMark U = bareAddMark N -
      (6 * (Fintype.card (Lattice N) : ℂ)) • (1 : Grassmann N) := by
  unfold shiftedMark bareAddMark
  simp_rw [localShift_eq, Finset.sum_sub_distrib]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [mul_comm (Fintype.card (Lattice N) : ℂ) 6]

end
end DoubledMassTarget
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassTarget.localRawMass
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.literalBilinears
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.localShift
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.localShift_eq
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.shiftedMark
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.bareAddMark
#print axioms TargetCenteredSusceptibility.DoubledMassTarget.shiftedMark_eq
