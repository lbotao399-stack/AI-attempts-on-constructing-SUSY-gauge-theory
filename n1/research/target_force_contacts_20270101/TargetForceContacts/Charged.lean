import TargetForceContacts.Tail

/-! Entrywise identification of the long part beyond the polynomial propagation radius. -/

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
variable (cut : Paper.Lattice N) (V : GaugeField N)

theorem off_origin (h : Regular V) (i k : Component N)
    (m : ℕ) (d : 1 + m * 2 < separation i.1 k.1) :
    (1 - overlap cut V) i k =
      -(onSpin gammaFive * (projector (frame adjointHom V cut).H -
        approxP (frame adjointHom V cut).H m) : FieldOp N) i k := by
  have ne : i.1 ≠ k.1 := by
    intro eq
    rw [eq, separation_self] at d
    omega
  have neq : i ≠ k := fun e => ne (congrArg Prod.fst e)
  have a : (onSpin gammaFive * approxP (frame adjointHom V cut).H m : FieldOp N) i k = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases g : i.1 = j.1
    · have z : approxP (frame adjointHom V cut).H m j k = 0 :=
        (approximateLocal (N := N) adjointHom cut m).stops V j k (by rw [← g]; exact d)
      rw [z, mul_zero]
    simp [onSpin, g]
  rw [← overlap_is cut V h, overlap_split, mul_sub]
  simp only [Matrix.sub_apply, Matrix.add_apply, a, sub_zero]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne neq,
    onSpin, Matrix.of_apply, if_neg ne, sub_zero, smul_zero, zero_add, zero_sub]

theorem long_exact (h : Regular V) (i l : Component N)
    (m : ℕ) (d : 1 + m * 2 < separation i.1 l.1) :
    ((1 - overlap cut V) * C₀) i l = longPart cut V m i l := by
  rw [longPart, ← neg_mul, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases g : k.1 = l.1
  · rw [Matrix.neg_apply, off_origin cut V h i k m (by rw [g]; exact d)]
  simp [onSpin, g]

end
end TargetForceContacts

#print axioms TargetForceContacts.off_origin
#print axioms TargetForceContacts.long_exact
