import TargetBilinearContacts.Triangle

/-! The integrated reparametrization has the physical Pfaffian degree. Its polynomial form includes the exceptional point t = -1. -/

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
open Polynomial

theorem reparam_degree (d : ℕ) (P : ℂ[X]) : (reparam d P).natDegree ≤ d := by
  unfold reparam
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have a : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow]
  have f : (1 + (X : ℂ[X])).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have g : (d-j) * (1 + (X : ℂ[X])).natDegree ≤ d-j :=
    (Nat.mul_le_mul_left _ f).trans (by simp)
  have b := natDegree_C_mul_le (P.coeff j) (X^j)
  rw [natDegree_X_pow] at b
  omega

theorem actual_degree (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (u : Bool) :
    (nativePoly N β c u).natDegree ≤ pfDegree N := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases h : j ≤ Fintype.card (Component N)
  · rw [native_coeff _ _ _ _ _ h]
    have hz : jetDensity (N := N) β c u j = 0 := by
      funext U
      by_cases hw : wilsonWeight β c U = 0
      · simp [jetDensity,hw]
      have g := (wilsonFamily N β hc).regular U hw
      simp only [Pi.zero_apply]
      cases u
      · rw [additive_point _ _ _ _ h, rawPoint_reparam _ _ g,
          coeff_eq_zero_of_natDegree_lt ((reparam_degree _ _).trans_lt hj), mul_zero]
      rw [centered_point _ _ _ _ h,
        coeff_eq_zero_of_natDegree_lt ((centeredPoint_degree _ _ g).trans_lt hj), mul_zero]
    simp [hz]
  unfold nativePoly
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_C_mul_X_pow]
  split <;> first | rfl | omega

theorem full_polynomial (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    nativePoly N β c false = reparam (pfDegree N) (nativePoly N β c true) := by
  ext j
  by_cases h : j ≤ pfDegree N
  · rw [triangle _ _ hc j h, reparam_coeff _ _ j h]
  rw [coeff_eq_zero_of_natDegree_lt ((actual_degree _ _ hc _).trans_lt (lt_of_not_ge h)),
    coeff_eq_zero_of_natDegree_lt ((reparam_degree _ _).trans_lt (lt_of_not_ge h))]

theorem actual_eval (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (z : ℂ) (h : 1 + z ≠ 0) :
    (nativePoly N β c false).eval z =
      (1+z)^pfDegree N * actualCenterPartition N β c (z/(1+z)) := by
  rw [full_polynomial N β hc, reparam_eval _ _ (actual_degree N β hc true) z h,
    center_all N β hc]

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.reparam_degree
#print axioms TargetBilinearContacts.actual_degree
#print axioms TargetBilinearContacts.full_polynomial
#print axioms TargetBilinearContacts.actual_eval
