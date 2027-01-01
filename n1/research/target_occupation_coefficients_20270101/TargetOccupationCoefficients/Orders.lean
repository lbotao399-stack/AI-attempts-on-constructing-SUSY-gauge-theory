import TargetOccupationCoefficients.Integrals

/-! After the finite expansion, every order has a literal reading, with the physical zero-mass vacuum. Orders beyond the roster vanish. -/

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
variable (β : ℝ) (hc : IsCutoff c)

theorem all_orders (N : ℕ+) (j : ℕ) :
    (nativePoly N β c true).coeff j =
      ∑ a ∈ stratum N j, read N β c hc (word a 1) := by
  by_cases h : j ≤ Fintype.card (Component N)
  · exact exact_reading β hc N j h
  have e : stratum N j = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    have p := (membership ha).2.2
    rw [twice] at h
    omega
  rw [e,Finset.sum_empty,nativePoly,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  have ne : j ≠ k := fun u => h (u ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  simp [ne]

include hc in
theorem from_atoms (N : ℕ+) (j : ℕ) :
    (nativePoly N β c true).coeff j =
      ∫ U, ∑ a ∈ stratum N j, atom β c a U ∂gaugeMeasure (N*2) := by
  rw [all_orders β hc N j,integral_finsetSum _ (fun a _ => atom_integrable β hc a)]
  exact Finset.sum_congr rfl fun a _ => (atom_integral β hc a).symm

include hc in
theorem finite_degree (N : ℕ+) (j : ℕ) (h : (roster N).length < j) :
    (nativePoly N β c true).coeff j = 0 := by
  rw [all_orders β hc N j]
  exact Finset.sum_eq_zero fun _ ha => (h.not_ge (membership ha).2.2).elim

include hc in
theorem support_even (s : OnSupport N c) (j : ℕ) (h : Odd j) :
    (nativePoly N β c true).coeff j = 0 := by
  rw [all_orders β hc N j]
  refine Finset.sum_eq_zero fun a ha => odd_read β hc s a (membership ha).1 ?_
  rwa [← (membership ha).2.1]

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.all_orders
#print axioms TargetOccupationCoefficients.from_atoms
#print axioms TargetOccupationCoefficients.finite_degree
#print axioms TargetOccupationCoefficients.support_even
