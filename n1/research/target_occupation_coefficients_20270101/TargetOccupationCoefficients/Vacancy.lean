import TargetOccupationCoefficients.Ordering

/-! At a fixed regular gauge field, the distinct centered insertions have mass one. Excluding a set of slots has a determinant formula. -/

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
def packet (D : FieldOp N) (l : List (Slot N)) : ℂ :=
  ∑ a ∈ orderedSets l, TargetDistinctPairContacts.cofactor D (word a 1)

theorem packet_eq (D : FieldOp N) (l : List (Slot N)) (hl : l.Nodup) :
    packet D l = TargetDistinctPairContacts.cofactor D (word l 0) := by
  have h := generating_eval D l 1
  have k := rescale l hl (one_ne_zero : (1:ℝ) ≠ 0)
  simp only [Complex.ofReal_one,inv_one,sub_self,one_pow,one_smul] at k
  rw [k] at h
  simpa only [packet,generating,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,
    mul_one] using h

theorem vacancy (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U)
    (l : List (Slot N)) (hl : l.Nodup) :
    packet (overlap cut U) l ^ 2 = (switched (overlap cut U) l 0).det := by
  rw [packet_eq _ _ hl,TargetDistinctPairContacts.square _ (overlap_transpose cut U g) l hl]

theorem normalized (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U) :
    packet (overlap cut U) (roster N) = 1 := by
  have u := point_real cut U g 1
  rw [← generating_eq cut U g, generating_eval,Complex.ofReal_one] at u
  have k := rescale (roster N) (unique N) (one_ne_zero : (1:ℝ) ≠ 0)
  simp only [Complex.ofReal_one,inv_one,sub_self,one_pow,one_smul] at k
  rw [k,gluinoIntegral,massive_one,mul_one,add_zero,div_self charge_ne] at u
  rw [packet_eq _ _ (unique N),u]

theorem cap (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U)
    (a : List (Slot N)) (ha : a.Nodup) :
    TargetDistinctPairContacts.cofactor (overlap cut U) (word a 1) ≤ 1 := by
  obtain ⟨r,hr,e⟩ := in_order a ha
  have h := (Finset.mem_filter.mp hr).1
  rw [← same cut U g (membership hr).1 e]
  exact (Finset.single_le_sum (fun l hl =>
    distinct cut U g l (sub_nodup (unique N) hl) zero_le_one le_rfl) h).trans_eq
    (normalized cut U g)

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.packet
#print axioms TargetOccupationCoefficients.packet_eq
#print axioms TargetOccupationCoefficients.vacancy
#print axioms TargetOccupationCoefficients.normalized
#print axioms TargetOccupationCoefficients.cap
