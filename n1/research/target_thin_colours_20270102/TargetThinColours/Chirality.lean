import TargetThinColours.Root

/-! The orientation for negative chirality is (3,2). Each local singlet is half of the corresponding original field. -/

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
open Matrix

def field (r : Root N) : Grassmann N :=
  ∑ i : Fin 3, TargetDistinctPairContacts.mark (place r i) 1

theorem one_colour (r : Root N) (i : Fin 3) :
    ∑ a : Fin 4, ∑ b : Fin 4,
      (chargeConj * ((1/2 : ℂ) • (1 + (if r.2 then (1:ℂ) else -1) • gammaFive))) a b •
        (gluino (r.1,a,i) * gluino (r.1,b,i)) = (2:ℂ) • letter (place r i) := by
  rcases r with ⟨x, (_|_)⟩
  · simp [Fin.sum_univ_four, chargeConj, gammaFive, Matrix.mul_apply, Matrix.one_apply,
      letter,place,pairs,show ∀ p : Component N, gluino p = gen p from fun _ => rfl]
    rw [gen_swap (x,(2:Fin 4),i) (x,(3:Fin 4),i)]
    module
  · simp [Fin.sum_univ_four, chargeConj, gammaFive, Matrix.mul_apply, Matrix.one_apply,
      letter,place,pairs,show ∀ p : Component N, gluino p = gen p from fun _ => rfl]
    rw [gen_swap (x,(1:Fin 4),i) (x,(0:Fin 4),i)]
    module

theorem physical_field (r : Root N) (U : GaugeField (N*2)) :
    latticeField r.1 U (.bilinear r.2) = (2:ℂ) • field r := by
  change (∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 3,
    (chargeConj * ((1/2 : ℂ) • (1 + (if r.2 then (1:ℂ) else -1) • gammaFive))) a b •
        (gluino (r.1,a,i) * gluino (r.1,b,i))) - (6:ℂ) • (1 : Grassmann N) = _
  have flip (f : Fin 4 → Fin 3 → Grassmann N) :
      ∑ i, ∑ j, f i j = ∑ j, ∑ i, f i j := Finset.sum_comm
  simp_rw [flip,one_colour]
  simp only [field,TargetDistinctPairContacts.mark_one,Finset.sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,← Finset.smul_sum]
  module

end
end TargetThinColours

#print axioms TargetThinColours.field
#print axioms TargetThinColours.one_colour
#print axioms TargetThinColours.physical_field
