import TargetDistinctPairContacts.Product

/-! Change only the marked rows. A marked row is replaced by the row of the identity minus t times its original row. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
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
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
def switches (l : List (Slot N)) (a : ℝ) (q : Slot N) : ℝ := if q ∈ l then a else 0

def gate (l : List (Slot N)) (t : ℝ) : FieldOp N :=
  Matrix.diagonal fun i => if ((pairs N).symm i).1 ∈ l then -(t : ℂ) else 1

def switched (D : FieldOp N) (l : List (Slot N)) (t : ℝ) : FieldOp N :=
  gate l t * D + slotMass (switches l 1)

theorem gate_det (l : List (Slot N)) (hl : l.Nodup) (t : ℝ) :
    det (gate l t) = ((-(t : ℂ)) ^ l.length)^2 := by
  rw [gate,det_diagonal,← Equiv.prod_comp (pairs N),Fintype.prod_prod_type]
  have a (q : Slot N) :
      (∏ b : Bool, if ((pairs N).symm (pairs N (q,b))).1 ∈ l then -(t : ℂ) else 1) =
        if q ∈ l.toFinset then (-(t : ℂ))^2 else 1 := by
    by_cases u : q ∈ l <;> simp [u, pow_two]
  simp_rw [a]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,List.toFinset_card_of_nodup hl,
    ← pow_mul,Nat.mul_comm,pow_mul]

theorem gate_cont (l : List (Slot N)) : Continuous (gate l) := by
  apply continuous_matrix
  intro i j
  by_cases r : i = j
  · by_cases e : ((pairs N).symm i).1 ∈ l <;> simp [gate,r.symm,e]
    <;> fun_prop
  · simp [gate,r]
    exact continuous_const

theorem switched_cont (D : FieldOp N) (l : List (Slot N)) :
    Continuous fun t => det (switched D l t) :=
  ((gate_cont l).mul continuous_const |>.add continuous_const).matrix_det

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.switches
#print axioms TargetDistinctPairContacts.gate
#print axioms TargetDistinctPairContacts.switched
#print axioms TargetDistinctPairContacts.gate_det
#print axioms TargetDistinctPairContacts.gate_cont
#print axioms TargetDistinctPairContacts.switched_cont
