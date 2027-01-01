import Mathlib

/-! Taylor coefficients for the scalar shift at the physical Pfaffian degree. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassJet
open Polynomial
open scoped BigOperators
noncomputable section

/-- Truncation through degree two of (1+t)^k F_center(t/(1+t)),
where F_center(0)=1 and its first coefficient is zero. -/
def additiveJet (k q : ℂ) : ℂ[X] :=
  1 + C k * X + C (k*(k-1)/2+q) * X^2

/-- The literal target half-sum of both bilinears subtracts 6V=k.
This is the quadratic Taylor polynomial of exp(-k t). -/
def negScalarJet (k : ℂ) : ℂ[X] :=
  1 - C k * X + C (k^2/2) * X^2

theorem additive_coeff0 (k q : ℂ) : (additiveJet k q).coeff 0 = 1 := by
  simp only [additiveJet, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

theorem additive_coeff1 (k q : ℂ) : (additiveJet k q).coeff 1 = k := by
  simp only [additiveJet, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

theorem additive_coeff2 (k q : ℂ) :
    (additiveJet k q).coeff 2 = k*(k-1)/2+q := by
  simp only [additiveJet, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

/-- Verify that the elementary binomial is the actual integer-volume one. -/
theorem choose_two_complex (k : ℕ) :
    (k.choose 2 : ℂ) = (k:ℂ)*((k:ℂ)-1)/2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show (k+1).choose 2 = k.choose 1 + k.choose 2 by
      simpa [add_comm] using (Nat.choose_succ_succ' k 1)]
    rw [Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

theorem shifted_coeff2 (k q : ℂ) :
    (negScalarJet k * additiveJet k q).coeff 2 = q-k/2 := by
  have h1 : (X * additiveJet k q).coeff 2 = k := by
    rw [show (X : ℂ[X]) = X^1 by simp]
    change ((X : ℂ[X])^1 * additiveJet k q).coeff (1+1) = k
    rw [coeff_X_pow_mul, additive_coeff1]
  have h2 : (X^2 * additiveJet k q).coeff 2 = 1 := by
    change ((X : ℂ[X])^2 * additiveJet k q).coeff (2+0) = 1
    rw [coeff_X_pow_mul, additive_coeff0]
  have h : negScalarJet k * additiveJet k q =
      additiveJet k q - C k * (X * additiveJet k q) +
        C (k^2/2) * (X^2 * additiveJet k q) := by
    unfold negScalarJet
    ring
  rw [h, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul,
    additive_coeff2, h1, h2]
  ring

theorem literalSixVolumeShift (v : ℕ) (q : ℂ) :
    q = (negScalarJet (6*(v:ℂ)) * additiveJet (6*(v:ℂ)) q).coeff 2
      + 3*(v:ℂ) := by
  rw [shifted_coeff2]
  ring

end
end DoubledMassJet
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassJet.additiveJet
#print axioms TargetCenteredSusceptibility.DoubledMassJet.negScalarJet
#print axioms TargetCenteredSusceptibility.DoubledMassJet.additive_coeff0
#print axioms TargetCenteredSusceptibility.DoubledMassJet.additive_coeff1
#print axioms TargetCenteredSusceptibility.DoubledMassJet.additive_coeff2
#print axioms TargetCenteredSusceptibility.DoubledMassJet.choose_two_complex
#print axioms TargetCenteredSusceptibility.DoubledMassJet.shifted_coeff2
#print axioms TargetCenteredSusceptibility.DoubledMassJet.literalSixVolumeShift
