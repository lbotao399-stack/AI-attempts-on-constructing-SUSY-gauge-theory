import ChargeLimit.BornResult
import ChargeLimit.CurrentCovariance

/-! Undo the gamma contractions. One spectator is fixed at the
field-strength label (k,l,1). With charge conjugation on the right
its spin column 1 picks out column 0 of the slash matrix. -/
noncomputable section
open Paper Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube Tubes
variable {g : Test} {F : Field} {G : Space → Mat} {p : Space × Space}
variable {k l α b μ : Fin 4}
open LatticeWard (euclideanRows)
open Physical.Frames (block sum_fields)

def freePair (x : Space) (k l : Fin 4) : Paper.Field → ℂ
  | .bilinear _ => 0
  | .strength i j t => tensor x i j k l * (spinLine x * chargeConj) t 1

lemma charge_column (M : Mat) (a : Fin 4) : (M * chargeConj) a 1 = M a 0 := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,chargeConj]

lemma pair_strength (x : Space) (k l i j t : Fin 4) :
    freePair x k l (.strength i j t) = tensor x i j k l * spinLine x t 0 := by
  rw [freePair,charge_column]

lemma first_contract (x : Space) (k l μ α : Fin 4) :
    ∑ d, euclideanRows 1 0 μ α d * freePair x k l d = S k l μ x α 0 := by
  rw [sum_fields,S,curvature]
  simp only [euclideanRows,zero_mul,Finset.sum_const_zero,zero_add,block,
    one_smul,zero_smul,add_zero,pair_strength,Matrix.sum_mul,Matrix.sum_apply,
    Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma second_contract (x : Space) (k l μ α : Fin 4) :
    ∑ d, euclideanRows 0 1 μ α d * freePair x k l d = T k l μ x α 0 := by
  rw [sum_fields,T,curvature]
  simp only [euclideanRows,zero_mul,Finset.sum_const_zero,zero_add,block,
    one_smul,zero_smul,pair_strength,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ChargeLimit.Born
