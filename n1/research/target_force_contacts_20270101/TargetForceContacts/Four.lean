import TargetForceContacts.Fold

/-! The ordered Wick quartet i,j,k,l. The contraction from slot one to slot four crosses both middle generators. -/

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

def four (i j k l : Component N) : Grassmann N :=
  gluino i * (gluino j * gluino k) * gluino l -
  C₀ i l • (gluino j * gluino k) - C₀ j k • wick i l +
  cross i (fun p => gluino p * gluino l) j k + cross l (wick i) j k

theorem expand_four (i j k l : Component N) :
    four i j k l =
      gluino i * gluino j * gluino k * gluino l -
      C₀ i j • (gluino k * gluino l) + C₀ i k • (gluino j * gluino l) -
      C₀ i l • (gluino j * gluino k) - C₀ j k • (gluino i * gluino l) +
      C₀ j l • (gluino i * gluino k) - C₀ k l • (gluino i * gluino j) +
      (C₀ i j * C₀ k l - C₀ i k * C₀ j l + C₀ i l * C₀ j k) • 1 := by
  have a (s) : C₀ l s = -C₀ s l := congrFun (congrFun (charge_transpose (N := N)) s) l
  simp only [four, cross, wick, a j, a k, mul_assoc, smul_sub]
  module

theorem fold_four (h : (L * C₀)ᵀ = -(L * C₀)) (i l : Component N) :
    foldPair L (fun j k => four i j k l) =
      wick i l * form (C₀ * L) - (L.trace / 2) • wick i l +
      (∑ k, L i k • (gluino k * gluino l)) + ∑ k, L l k • wick i k := by
  unfold four
  rw [fold_add, fold_add, fold_sub, fold_sub, fold_mul, fold_left, fold_scale,
      fold_charge L h, fold_cross L h, fold_cross L h]
  rw [wick, sub_mul, smul_mul_assoc, one_mul, mul_assoc, form_commute, mul_assoc]

end
end TargetForceContacts

#print axioms TargetForceContacts.four
#print axioms TargetForceContacts.expand_four
#print axioms TargetForceContacts.fold_four
