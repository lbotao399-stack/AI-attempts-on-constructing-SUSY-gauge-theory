import Su2Iteration.Bilinear

/-! Finite Grassmann exponential of the quadratic action difference, with the left logarithmic derivative computed term by term. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

def term (A : Op n) (i : Slot n) : Bra (Slot n) :=
  (1/2:ℂ) • (gen (Pi.single i 1) * gen (A i))

def factors (A : Op n) (L : List (Slot n)) : Bra (Slot n) :=
  (L.map fun i => 1 + term A i).prod

def weight (A : Op n) := factors A Finset.univ.toList

theorem even_term (A : Op n) (i : Slot n) :
    involute (term A i) = term A i := by
  simp only [term,map_smul,map_mul,gen,involute_ι,neg_mul_neg]

theorem term_central (A : Op n) (i : Slot n) (p : Bra (Slot n)) :
    p * term A i = term A i * p := by
  rw [term,mul_smul_comm,smul_mul_assoc,← mul_assoc,last_letter _ p,mul_assoc _ (involute p),
    last_letter _ (involute p),involute_involute,← mul_assoc]

theorem delete_pair (i : Slot n) (u v : Test (Slot n)) :
    contractLeft (coordinate i) (gen u * gen v) =
      u i • gen v - v i • gen u := by
  rw [coordinate_step,show contractLeft (coordinate i) (gen v) =
    algebraMap ℂ (Bra (Slot n)) (v i) from contractLeft_ι _ (coordinate i) v,
    Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]

theorem gen_twice (u : Test (Slot n)) : gen u * gen u = 0 :=
  ExteriorAlgebra.ι_sq_zero _

theorem delete_term_zero (A : Op n) (i j : Slot n) :
    contractLeft (coordinate i) (term A j) * term A j = 0 := by
  rw [term,map_smul,delete_pair,smul_mul_assoc,mul_smul_comm,sub_mul,smul_mul_assoc,
    smul_mul_assoc,← mul_assoc,← mul_assoc,gen_twice,zero_mul,gen_swap (A j),neg_mul,
    mul_assoc,gen_twice,mul_zero,neg_zero,smul_zero,smul_zero,sub_zero,smul_zero,smul_zero]

theorem delete_factors (A : Op n) (i : Slot n) (L : List (Slot n)) :
    contractLeft (coordinate i) (factors A L) =
      (L.map fun j => contractLeft (coordinate i) (term A j)).sum * factors A L := by
  induction L with
  | nil => simp [factors,contractLeft_one]
  | cons j L ih =>
    rw [show factors A (j::L) = (1 + term A j) * factors A L by simp [factors],
      delete_product,map_add,contractLeft_one,zero_add,map_add,map_one,even_term,ih,
      List.map_cons,List.sum_cons,add_mul (contractLeft (coordinate i) (term A j)),← mul_assoc (contractLeft (coordinate i) (term A j)),
      mul_add (contractLeft (coordinate i) (term A j)),mul_one,delete_term_zero,add_zero]
    congr 1
    rw [← mul_assoc,← mul_assoc,add_mul,one_mul,mul_add,mul_one,term_central A j (List.map (fun k => contractLeft (coordinate i) (term A k)) L).sum]

end XuGap.Su2Construction.Joint
end
