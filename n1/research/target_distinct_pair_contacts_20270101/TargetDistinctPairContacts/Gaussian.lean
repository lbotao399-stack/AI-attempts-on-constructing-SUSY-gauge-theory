import TargetDistinctPairContacts.Factor

/-! The undivided inserted Gaussian is a polynomial continuation of a separately charged Gaussian. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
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
open TargetLocalPairMass
theorem marked (D : FieldOp N) (l : List (Slot N)) (hl : l.Nodup)
    {t : ℝ} (ht : t ≠ 0) (h : Slot N → ℝ) :
    gaussian (onSpin chargeConj * (D + slotMass h)) * word l t =
      (-(t : ℂ)) ^ l.length •
        gaussian (onSpin chargeConj * (D + slotMass (h + switches l (-t⁻¹)))) := by
  induction l generalizing h with
  | nil =>
    have e : switches ([] : List (Slot N)) (-t⁻¹) = 0 := by ext; simp [switches]
    rw [e,add_zero]
    simp [word]
  | cons q l ih =>
    obtain ⟨x,k⟩ := List.nodup_cons.mp hl
    rw [show word (q::l) t = mark q t * word l t by simp [word],
      one_factor q ht,← mul_assoc,mul_smul_comm,← affine,smul_mul_assoc,ih k,
      smul_smul,List.length_cons,pow_succ',switches_cons q l x,add_assoc,
      ← add_comm (switches l (-t⁻¹))]

theorem marked_read (D : FieldOp N) (l : List (Slot N)) (hl : l.Nodup)
    (g : Dᵀ * onSpin chargeConj = onSpin chargeConj * D) {t : ℝ} (ht : t ≠ 0) :
    cofactor D (word l t) =
      (-(t : ℂ)) ^ l.length * oriented (D + slotMass (switches l (-t⁻¹))) := by
  have e := marked D l hl ht 0
  rw [zero_mass,add_zero,zero_add] at e
  have k : (D + slotMass (switches l (-t⁻¹)))ᵀ * onSpin chargeConj =
      onSpin chargeConj * (D + slotMass (switches l (-t⁻¹))) := by
    rw [transpose_add,slot_diag,add_mul,mul_add,g,slot_charge]
  rw [cofactor,e,map_smul,smul_eq_mul,mul_div_assoc,quotient k]

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.marked
#print axioms TargetDistinctPairContacts.marked_read
