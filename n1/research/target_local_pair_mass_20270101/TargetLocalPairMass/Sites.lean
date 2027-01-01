import TargetLocalPairMass.Density

/-! The actual local raw mass consists of six ordered pair products, with coefficient two. -/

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
theorem raw_site (x : Paper.Lattice N) :
    localRawMass x = (2 : ℂ) • ∑ i : Fin 3 × Bool, letter (x,i) := by
  rw [localRawMass]
  have flip (f : Fin 4 → Fin 3 → Grassmann N) :
      ∑ i, ∑ j, f i j = ∑ j, ∑ i, f i j := Finset.sum_comm
  simp_rw [flip]
  rw [Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_four,chargeConj,letter,pairs,show ∀ i : Component N, gluino i = gen i from fun _ => rfl]
  rw [gen_swap (x,(1:Fin 4),i) (x,(0:Fin 4),i),
      gen_swap (x,(2:Fin 4),i) (x,(3:Fin 4),i)]
  module

theorem raw_single (β : ℝ) (hc : IsCutoff c) (x : Paper.Lattice N) :
    0 ≤ read N β c hc (localRawMass x) := by
  rw [raw_site,map_smul,smul_eq_mul,map_sum]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
  simpa [factors] using read_nonneg β hc [(x,i)]

theorem raw_pair (β : ℝ) (hc : IsCutoff c) (x y : Paper.Lattice N) :
    0 ≤ read N β c hc (localRawMass x * localRawMass y) := by
  rw [raw_site,raw_site,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,Finset.sum_mul,map_sum]
  refine mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_))
  rw [Finset.mul_sum,map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  simpa [factors] using read_nonneg β hc [(x,i),(y,j)]

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.raw_site
#print axioms TargetLocalPairMass.raw_single
#print axioms TargetLocalPairMass.raw_pair
