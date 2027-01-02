import TargetThinColours.Three

/-! The unnormalised diagonal words are explicit polynomials in the same shifted field. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem quadratic (r : Root N) :
    singlet (fun _ : Fin 2 => r) =
      (field r)^2 + (2 : ℂ) • field r + (3 : ℂ) • (1 : Grassmann N) := by
  simp [two,field,Fin.sum_univ_three,pow_two,add_mul,mul_add,repeat_word]
  module

theorem rep_left (p q : Slot N) :
    TargetDistinctPairContacts.mark p 1 * (TargetDistinctPairContacts.mark p 1 * TargetDistinctPairContacts.mark q 1) =
    -TargetDistinctPairContacts.mark q 1 - (2 : ℂ) •
      (TargetDistinctPairContacts.mark p 1 * TargetDistinctPairContacts.mark q 1) := by
  rw [← mul_assoc,repeat_word,sub_mul,neg_mul,one_mul,smul_mul_assoc]

theorem rep_right (p q : Slot N) :
    TargetDistinctPairContacts.mark q 1 * (TargetDistinctPairContacts.mark p 1 * TargetDistinctPairContacts.mark q 1) =
    -TargetDistinctPairContacts.mark p 1 - (2 : ℂ) •
      (TargetDistinctPairContacts.mark p 1 * TargetDistinctPairContacts.mark q 1) := by
  rw [← mul_assoc,(commute q p).eq,mul_assoc,repeat_word,mul_sub,mul_neg,mul_one,mul_smul_comm]

theorem triple_rec (r : Root N) :
    singlet (fun _ : Fin 3 => r) =
      field r * singlet (fun _ : Fin 2 => r) +
        (4 : ℂ) • singlet (fun _ : Fin 2 => r) + (4 : ℂ) • field r := by
  simp [three,two,field,Fin.sum_univ_three,add_mul,mul_add,rep_left,rep_right]
  module

theorem cubic (r : Root N) :
    singlet (fun _ : Fin 3 => r) =
      (field r)^3 + (6 : ℂ) • (field r)^2 + (15 : ℂ) • field r +
        (12 : ℂ) • (1 : Grassmann N) := by
  rw [triple_rec,quadratic,pow_succ' _ 2,pow_two]
  simp only [mul_add,mul_smul_comm,mul_one]
  module

end
end TargetThinColours

#print axioms TargetThinColours.quadratic
#print axioms TargetThinColours.rep_left
#print axioms TargetThinColours.rep_right
#print axioms TargetThinColours.triple_rec
#print axioms TargetThinColours.cubic
