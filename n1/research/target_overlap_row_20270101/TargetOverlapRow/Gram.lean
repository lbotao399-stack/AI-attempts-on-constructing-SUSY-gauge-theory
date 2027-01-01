import TargetOverlapRow.Actual

/-! Exact row Gram identity for the contact split, retaining the original ordered pair. -/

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

theorem gram (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    (raw β c U)ᴴ * raw β c U =
      (star (price β c 0 U) * price β c 0 U) • (1 : FieldOp N) +
      (centered β c U)ᴴ * centered β c U := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [centered, price, jetDensity, hw]
  have hu := (wilsonFamily N β hc).regular U hw
  have p : (nativeA U)ᴴ * nativeA U + (nativeB U true)ᴴ * nativeB U true = 1 :=
    (actual_grams (opposite N) (fermionLinks U) hu).1
  have e : nativeA U * raw β c U = (-price β c 0 U) • (1 : FieldOp N) := by
    rw [← law_order, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact first_equation (law_vanish β c U) _ (skew_directions (opposite N) (fermionLinks U) hu).1
  have k : ∀ X : FieldOp N, (onSpin chargeConj * X)ᴴ * (onSpin chargeConj * X) = Xᴴ * X := by
    intro X
    rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc _ (onSpin _), charge_isometry, one_mul]
  rw [← complete _ _ (raw β c U) p, e, ← subtract_eq β hc U, k,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc, one_mul,
    smul_smul, star_neg, neg_mul_neg]

theorem raw_skew (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) (i j : Component N) :
    raw β c U j i = -raw β c U i j := by
  simp only [raw, slots, Matrix.of_apply, gen_swap j i, mul_neg, map_neg]

theorem center_skew (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) (i j : Component N) :
    centered β c U j i = -centered β c U i j := by
  have h : onSpin chargeConj j i = -onSpin chargeConj i j :=
    congrFun (congrFun (charge_transpose (N := N)) i) j
  simp only [centered, Matrix.sub_apply, Matrix.smul_apply, raw_skew β c U i j, h, smul_neg]
  abel

theorem row_diagonal (X : FieldOp N) (i : Component N) (h : ∀ j, X j i = -X i j) :
    (Xᴴ * X) i i = ↑(∑ j, ‖X i j‖ ^ 2 : ℝ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, h j, star_neg, neg_mul_neg, mul_comm, Complex.sq_norm,
    Complex.star_def, Complex.mul_conj]

end
end TargetOverlapRow

#print axioms TargetOverlapRow.gram
#print axioms TargetOverlapRow.raw_skew
#print axioms TargetOverlapRow.center_skew
#print axioms TargetOverlapRow.row_diagonal
