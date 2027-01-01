import TargetLocalPairMass.Path

/-! No field-dependent orientation choice. Normalize every Pfaffian by the same free charge form. -/

namespace TargetLocalPairMass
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
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
def oriented (D : FieldOp N) : ℂ :=
  pfaffian (pairs N) (onSpin chargeConj * D) / pfaffian (pairs N) (onSpin chargeConj)

theorem orientation_one : oriented (1 : FieldOp N) = 1 := by
  rw [oriented,mul_one,div_self charge_ne]

theorem oriented_real {D : FieldOp N}
    (a : onSpin realForm * D.map star = D * onSpin realForm) :
    star (oriented D) = oriented D := by
  have main : ∀ A : FieldOp N, onSpin realForm * A.map star = A * onSpin realForm →
      star (pfaffian (pairs N) (onSpin chargeConj*A)) =
        det (onSpin (N := N) realForm)*pfaffian (pairs N) (onSpin chargeConj*A) := by
    intro A e
    have j : onSpin (N:=N) realFormᵀ*onSpin realForm=1 := by rw [Paper.spin_mul,real_unit,Paper.spin_one]
    have b : A.map star=onSpin realFormᵀ*A*onSpin realForm := by
      rw [mul_assoc,← e,← mul_assoc,j,one_mul]
    have g : (onSpin chargeConj*A).map star=(onSpin (N:=N) chargeConj).map star*A.map star :=
      (starRingEnd ℂ).mapMatrix.map_mul _ _
    rw [← pfaffian_conj,← pfaffian_congr,g,spin_conj,charge_conj,b,spin_transpose,
      ← mul_assoc,← mul_assoc,Paper.spin_mul,charge_real,← Paper.spin_mul,mul_assoc (onSpin realFormᵀ)]
  have c : (1 : FieldOp N).map star = 1 := (starRingEnd ℂ).mapMatrix.map_one
  have b := main 1 (by rw [c,mul_one,one_mul])
  rw [mul_one] at b
  have d : det (onSpin (N:=N) realForm) ≠ 0 := by
    intro z
    rw [z,zero_mul] at b
    exact charge_ne (star_eq_zero.mp b)
  rw [oriented,star_div₀,main D a,b,mul_div_mul_left _ _ d]

theorem oriented_square {D : FieldOp N}
    (a : Dᵀ * onSpin chargeConj = onSpin chargeConj * D) :
    oriented D ^ 2 = det D := by
  rw [oriented,div_pow,pfaffian_sq_real_charge_nonnormal _ _ _
    (by rw [spin_conj,charge_conj]) field_square a]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 charge_ne)

theorem oriented_continuous : Continuous (oriented (N := N)) := by
  unfold oriented
  exact ((pfaffian_continuous _).comp (continuous_const.mul continuous_id)).div_const _

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.oriented
#print axioms TargetLocalPairMass.orientation_one
#print axioms TargetLocalPairMass.oriented_real
#print axioms TargetLocalPairMass.oriented_square
#print axioms TargetLocalPairMass.oriented_continuous
