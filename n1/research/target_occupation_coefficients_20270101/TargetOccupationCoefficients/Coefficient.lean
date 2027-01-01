import TargetOccupationCoefficients.Generating

/-! The j-th elementary sum is exactly the normalized charge polynomial coefficient. This also covers empty strata. -/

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
def stratum (N : ℕ+) (j : ℕ) : Finset (List (Slot N)) :=
  (orderedSets (roster N)).filter fun a => j = a.length

theorem membership {a : List (Slot N)} {j : ℕ} (ha : a ∈ stratum N j) :
    a.Nodup ∧ j = a.length ∧ j ≤ (roster N).length := by
  obtain ⟨p,q⟩ := Finset.mem_filter.mp ha
  exact ⟨sub_nodup (unique N) p,q,q.trans_le (subsequence p).length_le⟩

theorem coefficient (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U) (j : ℕ) :
    (point cut U).coeff j =
      ∑ a ∈ stratum N j, TargetDistinctPairContacts.cofactor (overlap cut U) (word a 1) := by
  rw [← generating_eq cut U g,generating,finsetSum_coeff,stratum,Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ => coeff_C_mul_X_pow _ _ _

theorem cutoff_degree (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U) (j : ℕ)
    (h : (roster N).length < j) : (point cut U).coeff j = 0 := by
  rw [coefficient cut U g]
  exact Finset.sum_eq_zero fun _ ha => (h.not_ge (membership ha).2.2).elim

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.stratum
#print axioms TargetOccupationCoefficients.membership
#print axioms TargetOccupationCoefficients.coefficient
#print axioms TargetOccupationCoefficients.cutoff_degree
