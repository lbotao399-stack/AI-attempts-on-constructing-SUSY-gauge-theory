import TargetOccupationCoefficients.Envelope

/-! The exact expected absolute tail after deleting every order below k. Only one actual partition function occurs. -/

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

def remainderCost (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico k (Fintype.card (Component N) + 1), ‖(nativePoly N β c true).coeff j‖ * t^j

include hc in
theorem split_orders (N : ℕ+) (k : ℕ) (hk : k ≤ Fintype.card (Component N)+1)
    {t : ℝ} (ht : 0 ≤ t) :
    remainderCost N β c k t = ‖actualCenterPartition N β c (t:ℂ)‖ -
      ∑ j ∈ Finset.range k, ‖(nativePoly N β c true).coeff j‖ * t^j := by
  rw [eq_sub_iff_add_eq,add_comm,remainderCost,Finset.sum_range_add_sum_Ico _ hk,
    weighted_total β hc N ht]

include hc in
theorem beyond_first (N : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    remainderCost N β c 2 t = ‖actualCenterPartition N β c (t:ℂ)‖ - 1 -
      ‖oddMass N β c‖ * t := by
  have k := component_card_two N
  rw [split_orders β hc N 2 (by omega) ht]
  simp [Finset.sum_range_succ,zero_coeff N β hc,oddMass,sub_sub]

include hc in
theorem beyond_two (N : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    remainderCost N β c 3 t = ‖actualCenterPartition N β c (t:ℂ)‖ - 1 -
      ‖oddMass N β c‖ * t - ‖actualCenterSecond N β c‖ * t^2 := by
  have k := component_card_two N
  rw [split_orders β hc N 3 (by omega) ht]
  simp [Finset.sum_range_succ,zero_coeff N β hc,oddMass,sub_sub,center_second_coeff]

theorem shrink (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (k : ℕ)
    {t R : ℝ} (p : 0 ≤ t) (q : t ≤ R) (u : 0 < R) :
    remainderCost N β c k t ≤ (t/R)^k * remainderCost N β c k R := by
  rw [remainderCost,remainderCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e := pow_le_pow_of_le_one (div_nonneg p u.le) ((div_le_one u).mpr q)
    (Finset.mem_Ico.mp hj).1
  have s := mul_le_mul_of_nonneg_right e (pow_nonneg u.le j)
  rwa [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ u.ne')] at s

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.remainderCost
#print axioms TargetOccupationCoefficients.split_orders
#print axioms TargetOccupationCoefficients.beyond_first
#print axioms TargetOccupationCoefficients.beyond_two
#print axioms TargetOccupationCoefficients.shrink
