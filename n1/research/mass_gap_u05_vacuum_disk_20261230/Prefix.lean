import SeaDisk.Insert
import BoundaryWords.TwoLetters

/-! Identify each appended charge pair with its literal two-letter word in the original slot order. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t : ℝ}
variable {z : ℂ} {k d j r : ℕ} {A B : Op n}
open Finset
variable {f : Rows (slotCount n) k}

def rowProduct (n : ℕ) (f : Rows (slotCount n) k) : Obs n :=
  (List.ofFn fun j => LatticeGap.row (fun i => f j (slotOrder n i))).prod

theorem product_value (U : Config n) (f : Rows (slotCount n) k) :
    berezin U 0 (rowProduct n f) =
      orderedWord (slotCount n) k (orderedMatrix (majoranaMatrix U 0)) f := by
  rw [rowProduct,berezin_rows,fieldWord]
  simp only [Equiv.apply_symm_apply]

omit [NeZero n] in
theorem append_charge (f : Rows (slotCount n) k) (x : Fin (slotCount n)) :
    rowProduct n (push f (orderedMatrix charge) x) =
      rowProduct n f * rawPair ((slotOrder n).symm x) := by
  rw [rowProduct,List.ofFn_add,List.prod_append]
  simp only [push,append_left,append_right]
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_cons,
    List.prod_nil,mul_one]
  change rowProduct n f * (LatticeGap.row (fun i => basisRow x (slotOrder n i)) *
    LatticeGap.row (fun i => orderedMatrix charge x (slotOrder n i))) = _
  have e : LatticeGap.row (fun i => basisRow x (slotOrder n i)) =
      FreeAlgebra.ι ℂ ((slotOrder n).symm x) := by
    simp only [LatticeGap.row,basisRow,← Equiv.symm_apply_eq,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [e,rawPair,orderedMatrix,Equiv.symm_apply_apply]

#print axioms SeaDisk.rowProduct
#print axioms SeaDisk.product_value
#print axioms SeaDisk.append_charge

end SeaDisk
end
