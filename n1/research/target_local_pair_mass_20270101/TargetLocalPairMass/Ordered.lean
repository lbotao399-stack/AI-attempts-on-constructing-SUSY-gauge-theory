import TargetLocalPairMass.Affine
import TargetLocalPairMass.Slope
import TargetLocalPairMass.Positive

/-! Every ordered product of full charge pairs has nonnegative density, including on the zero set of the unmarked integrand. -/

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
variable (cut : Paper.Lattice N) (U : GaugeField N)
def factors (l : List (Slot N)) : Grassmann N := (l.map letter).prod

theorem more (h : Slot N → ℝ) (hh : ∀ i, 0 ≤ h i) (q : Slot N) {t : ℝ}
    (ht : 0 ≤ t) (i : Slot N) : 0 ≤ (h + Pi.single q t : Slot N → ℝ) i := by
  rw [Pi.add_apply,Pi.single_apply]
  exact add_nonneg (hh _) (by split <;> first | exact ht | exact le_rfl)

theorem ordered (g : Regular U) (l : List (Slot N)) (h : Slot N → ℝ)
    (hh : ∀ i, 0 ≤ h i) :
    0 ≤ berezin (gaussian (onSpin chargeConj * (overlap cut U + slotMass h)) *
      factors l) / massIntegral N := by
  induction l generalizing h with
  | nil =>
    have e := pencil_charge cut U g h 1
    rw [finish] at e
    rw [show factors ([] : List (Slot N)) = 1 from rfl,mul_one,quotient e]
    exact positive cut U g h hh
  | cons q l ih =>
    refine slope (a := berezin (gaussian (onSpin chargeConj *
      (overlap cut U + slotMass h)) * factors l) / massIntegral N) ?_
    intro t ht
    have w := ih (h + Pi.single q t) (more h hh q ht)
    rw [affine,mul_assoc,add_mul,one_mul,smul_mul_assoc,mul_add,mul_smul_comm,
      map_add,map_smul,smul_eq_mul,add_div,mul_div_assoc] at w
    exact w

theorem unshifted (g : Regular U) (l : List (Slot N)) :
    0 ≤ berezin (gaussian (onSpin chargeConj * overlap cut U) * factors l) /
      massIntegral N := by
  simpa only [zero_mass,add_zero] using ordered cut U g l 0 fun _ => le_rfl

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.factors
#print axioms TargetLocalPairMass.more
#print axioms TargetLocalPairMass.ordered
#print axioms TargetLocalPairMass.unshifted
