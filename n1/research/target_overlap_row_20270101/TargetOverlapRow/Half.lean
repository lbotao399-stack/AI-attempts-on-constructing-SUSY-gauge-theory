import TargetOverlapRow.Gram

/-! A specified component sees at most half of the centered Frobenius square. -/

namespace TargetOverlapRow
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

theorem half_mass (X : FieldOp N) (h : ∀ i j, X j i = -X i j) (i : Component N) :
    2 * (∑ j, ‖X i j‖ ^ 2) ≤ ∑ k, ∑ j, ‖X k j‖ ^ 2 := by
  have z : X i i = 0 := by linear_combination (h i i) / 2
  rw [← Finset.add_sum_erase Finset.univ (fun k => ∑ j, ‖X k j‖ ^ 2) (Finset.mem_univ i),
    two_mul]
  apply add_le_add le_rfl
  rw [← Finset.add_sum_erase Finset.univ (fun k => ‖X i k‖ ^ 2) (Finset.mem_univ i), z,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  refine Finset.sum_le_sum fun k _ => ?_
  have u := Finset.single_le_sum (f := fun j => ‖X k j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rwa [h i k, norm_neg] at u

theorem contact_size (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) (i : Component N) :
    ∑ j, ‖raw β c U i j‖ ^ 2 =
      ‖price β c 0 U‖ ^ 2 + ∑ j, ‖centered β c U i j‖ ^ 2 := by
  have h := congrFun (congrFun (gram β hc U) i) i
  rw [row_diagonal _ _ (raw_skew β c U i), Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, row_diagonal _ _ (center_skew β c U i)] at h
  apply Complex.ofReal_injective
  rw [h, Complex.ofReal_add, Complex.sq_norm, Complex.star_def,
    mul_comm _ (price β c 0 U), Complex.mul_conj]

theorem each (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (U : GaugeField (N*2)) (i : Component N) :
    ∑ j, ‖raw β c U i j‖ ^ 2 ≤
      ‖price β c 0 U‖ * (‖price β c 0 U‖ + 2 * ‖price β c 2 U‖) := by
  have h := half_mass _ (center_skew β c U) i
  rw [centered_square β hc U, odd_point β s U, norm_zero] at h
  rw [contact_size β hc]
  linarith

end
end TargetOverlapRow

#print axioms TargetOverlapRow.half_mass
#print axioms TargetOverlapRow.contact_size
#print axioms TargetOverlapRow.each
