import TargetForceContacts.Array

/-! The undifferentiated long part of the charged equation kernel has a uniform operator bound. -/

namespace TargetForceContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
local notation "C₀" => onSpin (N := N) chargeConj
variable (cut : Paper.Lattice N) (V : GaugeField N)

theorem charge_norm : ‖(C₀ : FieldOp N)‖ = 1 := by
  have e := CStarRing.norm_star_mul_self (x := (C₀ : FieldOp N))
  rw [Matrix.star_eq_conjTranspose, charge_isometry, norm_one] at e
  nlinarith [norm_nonneg (C₀ : FieldOp N)]

def longPart (m : ℕ) : FieldOp N :=
  -(onSpin gammaFive * (projector (frame adjointHom V cut).H -
    approxP (frame adjointHom V cut).H m) * C₀)

theorem long_bound (h : Regular V) (m : ℕ) :
    ‖longPart cut V m‖ ≤ 256 * rho^m := by
  have s := band (N := N) adjointHom V cut (plaq_regular V h)
  rw [longPart, norm_neg]
  refine (norm_mul_le _ _).trans ?_
  rw [charge_norm, mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [chir cut V, one_mul]
  refine (projector_tail m s.good rho_lt).trans ?_
  have e : (1-rho)⁻¹ = 512 := by norm_num [rho]
  rw [e]
  have f := pow_nonneg rho_pos.le m
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right s.bound
    (by norm_num : (0:ℝ) ≤ 32)) (by positivity : 0 ≤ rho^m * 512)).trans ?_
  exact le_of_eq (by ring)

end
end TargetForceContacts

#print axioms TargetForceContacts.charge_norm
#print axioms TargetForceContacts.longPart
#print axioms TargetForceContacts.long_bound
