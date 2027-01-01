import TargetForceContacts.Four

/-! The trace correction cancels before integration. The coefficient in the spectator row is the raw, ordered product. -/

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

def responseSlot (g : ℂ) (i l : Component N) : Grassmann N :=
  g • wick i l + foldPair L (fun j k => four i j k l) +
  (L.trace / 2) • wick i l - ∑ k, L i k • wick k l

theorem fixed_scalar (i l : Component N) :
    (∑ k, L i k • (gluino k * gluino l)) - ∑ k, L i k • wick k l =
      (L * C₀) i l • (1 : Grassmann N) := by
  rw [← Finset.sum_sub_distrib, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [wick, smul_sub, smul_smul, sub_sub_cancel]

theorem resolve (h : (L * C₀)ᵀ = -(L * C₀)) (g : ℂ) (i l : Component N) :
    responseSlot L g i l =
      wick i l * (g • (1 : Grassmann N) + form (C₀ * L)) +
        ∑ k, L l k • (gluino i * gluino k) := by
  rw [responseSlot, fold_four L h, mul_add, mul_smul_comm, mul_one,
    ← TargetOverlapRow.cancel L h i l, ← fixed_scalar]
  abel

end
end TargetForceContacts

#print axioms TargetForceContacts.responseSlot
#print axioms TargetForceContacts.fixed_scalar
#print axioms TargetForceContacts.resolve
