import TargetLocalPairMass.Diagonal

/-! The oriented pair product and the diagonal matrix that marks it. -/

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
def letter (q : Slot N) : Grassmann N :=
  gen (pairs N (q,false)) * gen (pairs N (q,true))

theorem letter_nil (q : Slot N) : letter q * letter q = 0 := by
  unfold letter
  rw [mul_assoc, ← mul_assoc (gen (pairs N (q,true))), gen_swap (pairs N (q,true)),
    neg_mul, mul_assoc (gen (pairs N (q,false))), gen_sq,mul_zero,neg_zero,mul_zero]

theorem expand (h : Slot N → ℝ) :
    form (onSpin chargeConj * slotMass h) =
      ∑ q, (h q : ℂ) • letter q := by
  rw [form, ← Equiv.sum_comp (pairs N), Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have inner (b : Bool) :
      (∑ j, ((onSpin chargeConj * slotMass h : FieldOp N) (pairs N (q,b)) j) •
        (gen (pairs N (q,b)) * gen j)) =
      (h q : ℂ) • letter q := by
    rw [← Equiv.sum_comp (pairs N),Fintype.sum_prod_type]
    cases b <;> simp [slotMass,mul_diagonal,charge_pairing,pairing_apply,
      ite_mul,ite_smul,letter]
    rw [gen_swap (pairs N (q,true)),smul_neg,neg_neg]
  rw [Fintype.sum_bool,inner,inner,smul_add,← add_smul]
  norm_num

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.letter
#print axioms TargetLocalPairMass.letter_nil
#print axioms TargetLocalPairMass.expand
