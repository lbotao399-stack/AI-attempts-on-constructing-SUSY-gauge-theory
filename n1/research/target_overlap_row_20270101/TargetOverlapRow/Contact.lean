import TargetOverlapRow.Transport

/-! The scalar deletion has the same coefficient as the onsite part subtracted from the two-letter term. -/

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

theorem contact_entry (L : FieldOp N)
    (h : (L * onSpin (N := N) chargeConj)ᵀ = -(L * onSpin (N := N) chargeConj)) (i l : Component N) :
    (L * onSpin (N := N) chargeConj) i l = ∑ k, L l k * onSpin (N := N) chargeConj i k := by
  have f : (L * onSpin (N := N) chargeConj) i l = -(L * onSpin (N := N) chargeConj) l i :=
    congrFun (congrFun h l) i
  rw [f, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have a : onSpin (N := N) chargeConj k i = -onSpin (N := N) chargeConj i k :=
    congrFun (congrFun (charge_transpose (N := N)) i) k
  rw [a, mul_neg, neg_neg]

theorem cancel (L : FieldOp N)
    (h : (L * onSpin (N := N) chargeConj)ᵀ = -(L * onSpin (N := N) chargeConj)) (i l : Component N) :
    (∑ k, L l k • wick i k) + (L * onSpin (N := N) chargeConj) i l • (1 : Grassmann N) =
      ∑ k, L l k • (gluino i * gluino k) := by
  rw [contact_entry L h, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wick, smul_sub, smul_smul, sub_add_cancel]

def scalarField (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Component N)
    (W : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ l, (overlapSlope (opposite N) (fermionLinks U) e a * onSpin (N := N) chargeConj) i l •
    Paper.deriv l (W U)

def together (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Component N)
    (W : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : Grassmann N :=
  removedField e a i W U + scalarField e a i W U

theorem same_rule (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Component N)
    (W : GaugeField (N*2) → Grassmann N)
    (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) (hw : wilsonWeight β c U ≠ 0) :
    together e a i W U = ∑ l, ∑ k, overlapSlope (opposite N) (fermionLinks U) e a l k •
      ((gluino i * gluino k) * Paper.deriv l (W U)) := by
  simp only [together, removedField, scalarField, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrArg (fun r : Grassmann N => r * Paper.deriv l (W U))
    (cancel _ (varied_skew e a β hc U hw) i l)
  simpa only [add_mul, Finset.sum_mul, smul_mul_assoc, one_mul] using h

end
end TargetOverlapRow

#print axioms TargetOverlapRow.contact_entry
#print axioms TargetOverlapRow.cancel
#print axioms TargetOverlapRow.scalarField
#print axioms TargetOverlapRow.together
#print axioms TargetOverlapRow.same_rule
