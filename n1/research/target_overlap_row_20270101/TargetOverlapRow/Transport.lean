import TargetOverlapRow.RowPrice

/-! Skewness of the differentiated contact, with the target charge in the right slot. -/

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

theorem right_skew (cut : Paper.Lattice N) (V : GaugeField N) (h : Regular V) :
    (overlap cut V * onSpin chargeConj)ᵀ = -(overlap cut V * onSpin chargeConj) := by
  have a := overlap_transpose cut V h
  have t := congrArg (fun M : FieldOp N => onSpin chargeConj * M * onSpin chargeConj) a
  rw [← mul_assoc (onSpin _) (onSpin _) (overlap _ _), field_square, neg_mul, one_mul,
    mul_assoc (onSpin _) _ (onSpin _), mul_assoc _ (onSpin _) (onSpin _), field_square,
    mul_neg, mul_one, mul_neg] at t
  rw [Matrix.transpose_mul, charge_transpose, neg_mul]
  simpa only [neg_mul] using t

theorem varied_skew (e : Paper.Lattice N × Fin 4) (a : Fin 3)
    (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) (hw : wilsonWeight β c U ≠ 0) :
    (overlapSlope (opposite N) (fermionLinks U) e a * onSpin chargeConj)ᵀ =
      -(overlapSlope (opposite N) (fermionLinks U) e a * onSpin chargeConj) := by
  rcases e with ⟨x,μ⟩
  let F := fun t => turnLink (fineSite x,μ) a t U
  let w := wilsonFamily N β hc
  have c0 : ContinuousAt (fun t => w.density (F t)) 0 :=
    (w.continuous.comp (turnLink_path _ _ _)).continuousAt
  have nn := c0.eventually_ne (y := 0) (by unfold F; rw [turnLink_zero]; exact hw)
  let G := fun t => overlap (opposite N) (fermionLinks (F t)) * onSpin chargeConj
  let K := overlapSlope (opposite N) (fermionLinks U) (x,μ) a * onSpin chargeConj
  have h : HasDerivAt G K 0 := (fine_direction x μ a U β hc hw).mul_const _
  have k (i j) : HasDerivAt (fun t => G t i j) (K i j) 0 :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  ext i j
  refine (k j i).unique ((k i j).neg.congr_of_eventuallyEq ?_)
  filter_upwards [nn] with t ht
  exact congrFun (congrFun (right_skew (opposite N) _ (w.regular _ ht)) i) j

end
end TargetOverlapRow

#print axioms TargetOverlapRow.right_skew
#print axioms TargetOverlapRow.varied_skew
