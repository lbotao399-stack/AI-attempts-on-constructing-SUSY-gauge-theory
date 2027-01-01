import TargetLocalPairMass.Final

/-! A common path from raw to centered ordered insertions. An occupied pair always has its original orientation. -/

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
def mark (q : Slot N) (t : ℝ) : Grassmann N := letter q - (t : ℂ) • 1

def word (l : List (Slot N)) (t : ℝ) : Grassmann N :=
  (l.map (fun q => mark q t)).prod

def cofactor (D : FieldOp N) (X : Grassmann N) : ℂ :=
  berezin (gaussian (onSpin chargeConj * D) * X) / massIntegral N

theorem raw_word (l : List (Slot N)) : word l 0 = factors l := by
  simp [word,factors,mark]

theorem append_one (a : List (Slot N)) (q : Slot N) :
    factors (a ++ [q]) = factors a * letter q := by
  simp [factors]

theorem recurrence (D : FieldOp N) (a l : List (Slot N)) (q : Slot N) (t : ℝ) :
    cofactor D (factors a * word (q::l) t) =
      cofactor D (factors (a ++ [q]) * word l t) -
        (t : ℂ) * cofactor D (factors a * word l t) := by
  rw [show word (q::l) t = mark q t * word l t by simp [word],← mul_assoc,mark,
    mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,append_one]
  unfold cofactor
  rw [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,sub_div,mul_div_assoc]

theorem continuous_word (D : FieldOp N) (l a : List (Slot N)) :
    Continuous (fun t : ℝ => cofactor D (factors a * word l t)) := by
  induction l generalizing a with
  | nil =>
    simpa only [word,List.map_nil,List.prod_nil,mul_one] using
      (continuous_const (X := ℝ) (y := cofactor D (factors a)))
  | cons q l ih =>
    simp_rw [recurrence]
    exact (ih _).sub (Complex.continuous_ofReal.mul (ih _))

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.mark
#print axioms TargetDistinctPairContacts.word
#print axioms TargetDistinctPairContacts.cofactor
#print axioms TargetDistinctPairContacts.raw_word
#print axioms TargetDistinctPairContacts.append_one
#print axioms TargetDistinctPairContacts.recurrence
#print axioms TargetDistinctPairContacts.continuous_word
