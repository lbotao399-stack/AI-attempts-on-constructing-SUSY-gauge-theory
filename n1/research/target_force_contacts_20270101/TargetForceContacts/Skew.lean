import TargetOverlapRow.Array

/-! Index conventions for the left- and right-charged tangent of the overlap operator. -/

namespace TargetForceContacts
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
local notation "C₀" => onSpin (N := N) chargeConj
variable (L : FieldOp N)

theorem left_cancel : C₀ * (C₀ * L) = -L := by
  rw [← mul_assoc, field_square, neg_mul, one_mul]

theorem right_cancel (h : (L * C₀)ᵀ = -(L * C₀)) : C₀ * L * C₀ = -Lᵀ := by
  rw [transpose_mul, charge_transpose, neg_mul, neg_inj] at h
  rw [mul_assoc, ← h, ← mul_assoc, field_square, neg_mul, one_mul]

theorem left_skew (h : (L * C₀)ᵀ = -(L * C₀)) : (C₀ * L)ᵀ = -(C₀ * L) := by
  have a : Lᵀ * C₀ = C₀ * L := by
    have e := congrArg (fun B : FieldOp N => B * C₀) (right_cancel L h)
    rw [mul_assoc _ C₀ C₀, field_square, mul_neg, mul_one, neg_mul, neg_inj] at e
    exact e.symm
  rw [transpose_mul, charge_transpose, mul_neg, a]

theorem trace_contact (h : (L * C₀)ᵀ = -(L * C₀)) :
    (∑ j, ∑ k, (C₀ * L) j k * C₀ j k) = L.trace := by
  rw [Finset.sum_comm, show (∑ k, ∑ j, (C₀ * L) j k * C₀ j k) =
    ((C₀ * L)ᵀ * C₀).trace by rfl, left_skew L h, neg_mul, right_cancel L h,
    neg_neg, trace_transpose]

end
end TargetForceContacts

#print axioms TargetForceContacts.left_cancel
#print axioms TargetForceContacts.right_cancel
#print axioms TargetForceContacts.left_skew
#print axioms TargetForceContacts.trace_contact
