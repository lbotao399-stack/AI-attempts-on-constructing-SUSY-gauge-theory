import TargetWardResponse.Final

/-! The first coefficient can survive on a singular field. Keep every coefficient when reparametrizing the actual gauge density. -/

namespace TargetBilinearContacts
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
open TargetOverlapRow
open TargetForceContacts

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
theorem card_limit {j : ℕ} (h : j ≤ pfDegree N) : j ≤ Fintype.card (Component N) := by
  rw [comp_card]
  omega

theorem additive_point (U : GaugeField (N*2)) (β : ℝ) (c : SU2 → ℝ)
    (j : ℕ) (hj : j ≤ Fintype.card (Component N)) :
    jetDensity β c false j U = (wilsonWeight β c U : ℂ) *
      (rawPoint (opposite N) (fermionLinks U)).coeff j := by
  rw [rawPoint, DoubledMassNativeJets.point_coeff _ _ _ hj, ← mul_div_assoc]
  rfl

theorem centered_point (U : GaugeField (N*2)) (β : ℝ) (c : SU2 → ℝ)
    (j : ℕ) (hj : j ≤ Fintype.card (Component N)) :
    jetDensity β c true j U = (wilsonWeight β c U : ℂ) *
      (centeredPoint (opposite N) (fermionLinks U)).coeff j := by
  rw [centeredPoint, DoubledMassNativeJets.point_coeff _ _ _ hj, ← mul_div_assoc]
  rfl

theorem triangular_point (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2))
    (r : ℕ) (hr : r ≤ pfDegree N) :
    jetDensity β c false r U =
      ∑ j ∈ Finset.range (r+1), jetDensity β c true j U *
        (((pfDegree N - j).choose (r-j) : ℕ) : ℂ) := by
  by_cases h : wilsonWeight β c U = 0
  · simp [jetDensity, h]
  rw [additive_point _ _ _ _ (card_limit hr), rawPoint_reparam _ _
    ((wilsonFamily N β hc).regular U h), reparam_coeff _ _ r hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [centered_point _ _ _ _ (card_limit (u.trans hr)), mul_assoc]

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.card_limit
#print axioms TargetBilinearContacts.additive_point
#print axioms TargetBilinearContacts.centered_point
#print axioms TargetBilinearContacts.triangular_point
