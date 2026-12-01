-- SPDX-License-Identifier: Apache-2.0
import OctoberPatchReadouts

/-! Mean connector cost and the actual bond-branch threshold in the frozen kernel. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson
open scoped BigOperators Classical

variable (P : Patch) {G : Gauge} (C : KernelChoices) (Y : P.Connector G)

theorem best_le_roll_price :
    P.bondCost Y (P.best Y) ≤ ∑ x, P.weight x * P.bondCost Y (Y x) := by
  calc
    _ = (∑ x, P.weight x) * P.bondCost Y (P.best Y) := by rw [P.weight_sum, one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left ((P.bond_min Y).choose_spec _) (P.weight_nonneg x)

theorem actual_predictor_roll_price :
    (∑ r, P.predictorMass C Y r * ∑ x, P.weight x *
      G.price (P.predict C Y r * (Y x)⁻¹)) ≤ ∑ r, P.weight r * P.bondCost Y (Y r) := by
  have symm (u v : G.El) : G.price (u*v⁻¹) = G.price (v*u⁻¹) := by
    rw [← G.price_inv (u*v⁻¹), mul_inv_rev, inv_inv]
  have same (u : G.El) : (∑ x, P.weight x * G.price (u*(Y x)⁻¹)) = P.bondCost Y u := by
    unfold Patch.bondCost
    exact Finset.sum_congr rfl fun x _ => congrArg (P.weight x * ·) (symm u (Y x))
  simp_rw [same]
  rw [patch_predictor_readout P Y (P.bondCost Y)]
  split
  · exact best_le_roll_price P Y
  · rfl

theorem sampled_branch_budget :
    (if P.usesBest C Y then 0 else C.predictor_cut) ≤
      ∑ x, P.weight x * P.bondCost Y (Y x) := by
  split
  · refine Finset.sum_nonneg fun r _ => mul_nonneg (P.weight_nonneg r) ?_
    exact Finset.sum_nonneg fun x _ => mul_nonneg (P.weight_nonneg x) (G.price_range _).1
  · rename_i h
    exact (le_of_not_gt h).trans (best_le_roll_price P Y)

#print axioms best_le_roll_price
#print axioms actual_predictor_roll_price
#print axioms sampled_branch_budget
end OctoberRecovery
