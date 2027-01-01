import TargetOccupationCoefficients.Sublists

/-! An exact expansion in the physical Grassmann algebra, without inverting a Dirac matrix. -/

namespace TargetOccupationCoefficients
open YM.CF Filter
open Paper hiding factors word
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
open TargetDistinctPairContacts
open Polynomial
def seriesWord (l : List (Slot N)) (z : ℂ) : Grassmann N :=
  ∑ a ∈ orderedSets l, (z ^ a.length) • word a 1

theorem step (q : Slot N) (l : List (Slot N)) (hl : (q::l).Nodup) (z : ℂ) :
    seriesWord (q::l) z =
      (1 + z • TargetDistinctPairContacts.mark q 1) * seriesWord l z := by
  rw [seriesWord,insert_sum q l hl, seriesWord,add_mul,one_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.length_cons,pow_succ',show word (q::a) 1 =
    TargetDistinctPairContacts.mark q 1 * word a 1 by simp [word],
    smul_mul_assoc,mul_smul_comm,smul_smul]

theorem isolate (q : Slot N) {z : ℝ} (h : z ≠ 0) :
    (1 + (z : ℂ) • TargetDistinctPairContacts.mark q 1) =
      (z : ℂ) • TargetDistinctPairContacts.mark q (1-z⁻¹) := by
  simp only [TargetDistinctPairContacts.mark,Complex.ofReal_one,Complex.ofReal_sub,
    Complex.ofReal_inv,smul_sub,sub_smul,one_smul,smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h)]
  abel

theorem rescale (l : List (Slot N)) (hl : l.Nodup) {z : ℝ} (h : z ≠ 0) :
    seriesWord l z = (z : ℂ)^l.length • word l (1-z⁻¹) := by
  induction l with
  | nil => simp [seriesWord,orderedSets,word]
  | cons q l ih =>
    rw [step q l hl,isolate q h,ih hl.of_cons,List.length_cons,pow_succ',
      smul_mul_assoc,mul_smul_comm,smul_smul]
    simp [word]

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.seriesWord
#print axioms TargetOccupationCoefficients.step
#print axioms TargetOccupationCoefficients.isolate
#print axioms TargetOccupationCoefficients.rescale
