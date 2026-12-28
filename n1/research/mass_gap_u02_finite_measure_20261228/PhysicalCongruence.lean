import XuGap.WordCongruence
import XuGap.PhysicalContact

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Transport in the literal site, spin and adjoint-color labeling
-/

variable {n k : ℕ}

theorem order_mul (M B : Op n) :
    orderedMatrix (M * B) = orderedMatrix M * orderedMatrix B := by
  ext i j
  exact (Equiv.sum_comp (slotOrder n).symm
    (fun a => M ((slotOrder n).symm i) a * B a ((slotOrder n).symm j))).symm

theorem order_transpose (M : Op n) : orderedMatrix Mᵀ = (orderedMatrix M)ᵀ := rfl

theorem order_det (M : Op n) : (orderedMatrix M).det = M.det :=
  Matrix.det_reindex_self (slotOrder n) M

theorem change_ordered (T : Op n) (f : Fin k → Slot n → ℂ) :
    orderRows (fun j => f j ᵥ* T) = changeRows (orderedMatrix T) (orderRows f) :=
  funext (fun j => ordered_vec (f j) T)

attribute [local instance] slot_nonzero

theorem source_congruence [NeZero n] (M T : Op n) (s : Skew (orderedMatrix M))
    (f : Fin k → Slot n → ℂ) :
    orderedWord (slotCount n) k (orderedMatrix (Tᵀ * M * T))
        (orderRows (fun j => f j ᵥ* T)) =
      orderedWord (slotCount n) k (orderedMatrix M) (orderRows f) * T.det := by
  rw [order_mul,order_mul,order_transpose,change_ordered,word_congruence _ _ s,order_det]

theorem vacuum_congruence [NeZero n] (M T : Op n) (s : Skew (orderedMatrix M)) :
    pfaffianOrdered (slotCount n) (orderedMatrix (Tᵀ * M * T)) =
      pfaffianOrdered (slotCount n) (orderedMatrix M) * T.det := by
  rw [order_mul,order_mul,order_transpose,pfaffian_congruence _ _ s,order_det]

#print axioms XuGap.OriginalMeasure.order_mul
#print axioms XuGap.OriginalMeasure.order_transpose
#print axioms XuGap.OriginalMeasure.order_det
#print axioms XuGap.OriginalMeasure.change_ordered
#print axioms XuGap.OriginalMeasure.source_congruence
#print axioms XuGap.OriginalMeasure.vacuum_congruence

end XuGap.OriginalMeasure
