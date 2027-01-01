import TargetOccupationCoefficients.Location
import TargetOccupationCoefficients.Ordering

/-! On the actual index-four support, vanishing of odd total coefficients is termwise, including at zero modes. -/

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
theorem odd_coefficient (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U)
    (k : ℤ) (hi : latticeIndex cut U = 4*k) (j : ℕ) (h : Odd j) :
    (point cut U).coeff j = 0 := by
  have u := flip_coeff (centeredPoint cut U) j
  rw [centeredPoint_even cut U g k hi,h.neg_one_pow] at u
  rw [point,coeff_mul_C]
  suffices w : (centeredPoint cut U).coeff j = 0 by rw [w,zero_mul]
  linear_combination u/2

theorem odd_zero (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U)
    (k : ℤ) (hi : latticeIndex cut U = 4*k)
    (a : List (Slot N)) (ha : a.Nodup) (h : Odd a.length) :
    TargetDistinctPairContacts.cofactor (overlap cut U) (word a 1) = 0 := by
  have u := odd_coefficient cut U g k hi _ h
  rw [coefficient cut U g] at u
  obtain ⟨r,hr,e⟩ := in_order a ha
  rw [← same cut U g (membership hr).1 e]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun b hb =>
    distinct cut U g b (membership hb).1 zero_le_one le_rfl)).mp u r hr

theorem odd_atom (β : ℝ) (s : OnSupport N c) (U : GaugeField (N*2))
    (a : List (Slot N)) (ha : a.Nodup) (h : Odd a.length) : atom β c a U = 0 := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [atom,nativeDensity,hw]
  obtain ⟨g,k,hi⟩ := s β U hw
  rw [← amount β c U a,show actualD U = overlap (opposite N) (fermionLinks U) by rfl,
    odd_zero _ _ g k hi a ha h,mul_zero,zero_mul,zero_div]

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.odd_coefficient
#print axioms TargetOccupationCoefficients.odd_zero
#print axioms TargetOccupationCoefficients.odd_atom
