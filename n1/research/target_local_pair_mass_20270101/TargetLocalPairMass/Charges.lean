import TargetLocalPairMass.Shift

/-! Any mask with bounded row and column sums. Both linear terms are charged at their original sites. -/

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
variable (β : ℝ) (hc : IsCutoff c)
variable (g : Paper.Lattice N → Paper.Lattice N → ℝ)
theorem charges {D : ℝ} (row : ∀ x, ∑ y, g x y ≤ D) (col : ∀ y, ∑ x, g x y ≤ D) :
    ∑ x, ∑ y, g x y * marginal β hc x ≤
      D * (12 * (Fintype.card (Paper.Lattice N) : ℝ) + 2 * ‖oddMass N β c‖) ∧
    ∑ x, ∑ y, g x y * marginal β hc y ≤
      D * (12 * (Fintype.card (Paper.Lattice N) : ℝ) + 2 * ‖oddMass N β c‖) ∧
    ∑ x, ∑ y, g x y ≤ D * Fintype.card (Paper.Lattice N) := by
  rw [← total_marginal N β hc,Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun x _ => ?_,?_,?_⟩
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row x) (marginal_nonneg β hc x)
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (col y) (marginal_nonneg β hc y)
  · refine (Finset.sum_le_sum fun x _ => row x).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

theorem identity :
    shiftedWindow β hc g = rawWindow β hc g + 18 * (∑ x, ∑ y, g x y) -
      3/2 * ((∑ x, ∑ y, g x y * marginal β hc x) +
             (∑ x, ∑ y, g x y * marginal β hc y)) := by
  unfold shiftedWindow rawWindow
  rw [mul_add (3/2 : ℝ)]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [expand_shift]
  ring

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.charges
#print axioms TargetLocalPairMass.identity
