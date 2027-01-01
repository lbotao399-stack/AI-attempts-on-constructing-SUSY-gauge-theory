import TargetForceContacts.Far

/-! The raw and centered equations on the original gauge law, including singular configurations. -/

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
variable (i : Component N) (v : GaugeField (N*2) → Component N → ℂ)

theorem raw_equation (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    actualD U * raw β c U = price β c 0 U • C₀ := by
  have a : nativeB U true = C₀ * (1 - actualD U) := by rfl
  have h := congrArg (fun T : FieldOp N => C₀ * T) (subtract_eq β hc U)
  change C₀ * (C₀ * centered β c U) = C₀ * (nativeB U true * raw β c U) at h
  rw [a, mul_assoc C₀, left_cancel, left_cancel, neg_inj, sub_mul, one_mul,
      centered, sub_right_inj] at h
  exact h.symm

theorem centered_equation (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    actualD U * centered β c U = price β c 0 U • ((1 - actualD U) * C₀) := by
  rw [centered, Matrix.mul_sub, raw_equation β hc U, Matrix.mul_smul, sub_mul, one_mul,
    smul_sub]

def eqMark (U : GaugeField (N*2)) : FieldOp N :=
  Matrix.of fun j l => actualD U i j * v U l

theorem ordered_evaluation (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    joint β c (eqMark i v) U =
      price β c 0 U * ∑ l, ((1 - actualD U) * C₀) i l * v U l := by
  rw [joint, mark_value, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e := congrFun (congrFun (centered_equation β hc U) i) l
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at e
  simp only [eqMark, Matrix.of_apply, ← mul_assoc, ← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end
end TargetForceContacts

#print axioms TargetForceContacts.raw_equation
#print axioms TargetForceContacts.centered_equation
#print axioms TargetForceContacts.eqMark
#print axioms TargetForceContacts.ordered_evaluation
