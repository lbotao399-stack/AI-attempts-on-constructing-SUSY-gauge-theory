import TargetForceContacts.Cross

/-! The diagonal contraction keeps the entire trace, including coincident component labels. -/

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

theorem fold_charge (h : (L * C₀)ᵀ = -(L * C₀)) (g : Grassmann N) :
    foldPair L (fun j k => C₀ j k • g) = (L.trace / 2) • g := by
  simp only [foldPair, smul_smul, ← Finset.sum_smul, trace_contact L h]
  rw [show (1/2:ℂ) * L.trace = L.trace/2 by ring]

theorem fold_gen : foldPair L (fun j k => gluino j * gluino k) = form (C₀ * L) := rfl

theorem fold_left (g : Grassmann N) :
    foldPair L (fun j k => g * (gluino j * gluino k)) = g * form (C₀ * L) := by
  rw [← fold_gen]
  simp only [foldPair, mul_smul_comm, Finset.mul_sum]

theorem fold_scale (z : ℂ) :
    foldPair L (fun j k => z • (gluino j * gluino k)) = z • form (C₀ * L) := by
  rw [← fold_gen]
  simp only [foldPair, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_smul]
  congr 1
  ring

end
end TargetForceContacts

#print axioms TargetForceContacts.fold_charge
#print axioms TargetForceContacts.fold_gen
#print axioms TargetForceContacts.fold_left
#print axioms TargetForceContacts.fold_scale
