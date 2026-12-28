import XuGap.PairIntegration
import XuGap.CoordinateTail

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Repeated positive traces of the physical spectator assignment

Allocate each traced coordinate to exactly one copy. The recursion
retains all placements and takes the coordinate sums before roots.
-/

variable {n : ℕ}

def traceProducts (l : List (Line n)) : ℕ → PairData n → PairData n → ℝ
  | 0, P, Q => assign l (fun a b => P a * Q b)
  | k+1, P, Q => traceProducts l k (slotTrace P) Q + traceProducts l k P (slotTrace Q)

def traceRadicals (l : List (Line n)) : ℕ → PairData n → PairData n → ℝ
  | 0, P, Q => pairedRoot P Q l
  | k+1, P, Q => traceRadicals l k (slotTrace P) Q + traceRadicals l k P (slotTrace Q)

theorem traceProducts_nn (l : List (Line n)) (k : ℕ) {P Q : PairData n}
    (p : ∀ a, 0 ≤ P a) (q : ∀ b, 0 ≤ Q b) : 0 ≤ traceProducts l k P Q := by
  induction k generalizing P Q with
  | zero => exact split_nonneg _ _ fun a b => mul_nonneg (p a) (q b)
  | succ k ih => exact add_nonneg (ih (slotTrace_nn p) q) (ih p (slotTrace_nn q))

theorem traceRadicals_nn (l : List (Line n)) (k : ℕ) (P Q : PairData n) :
    0 ≤ traceRadicals l k P Q := by
  induction k generalizing P Q with
  | zero => exact pairedRoot_nn _ _ _
  | succ k ih => exact add_nonneg (ih _ _) (ih _ _)

theorem traceProducts_step (l : List (Line n)) (k : ℕ) (P Q : PairData n) :
    ∑ i : Slot n, traceProducts (coordinate i :: l) k P Q = traceProducts l (k+1) P Q := by
  induction k generalizing P Q with
  | zero =>
    simp only [traceProducts,assign_cons,sum_add_distrib]
    rw [split_finite_sum l (fun i a b => P (coordinate i :: a) * Q b),
      split_finite_sum l (fun i a b => P a * Q (coordinate i :: b))]
    simp only [slotTrace,Finset.sum_mul,Finset.mul_sum]
  | succ k ih =>
    change ∑ i : Slot n, (traceProducts (coordinate i :: l) k (slotTrace P) Q +
      traceProducts (coordinate i :: l) k P (slotTrace Q)) =
        traceProducts l (k+1) (slotTrace P) Q + traceProducts l (k+1) P (slotTrace Q)
    rw [sum_add_distrib,ih,ih]

theorem trace_to_first (l : List (Line n)) (k : ℕ) {P Q : PairData n}
    (p : ∀ a, 0 ≤ P a) (q : ∀ b, 0 ≤ Q b) :
    Real.sqrt (traceProducts l k P Q) ≤ traceRadicals l k P Q := by
  induction k generalizing P Q with
  | zero => exact paired_radical p q l
  | succ k ih =>
    rw [traceProducts,traceRadicals]
    exact (radical_subadditive (traceProducts_nn l k (slotTrace_nn p) q)
      (traceProducts_nn l k p (slotTrace_nn q))).trans
        (add_le_add (ih (slotTrace_nn p) q) (ih p (slotTrace_nn q)))

theorem trace_single (l : List (Line n)) (P : PairData n) :
    traceRadicals l 1 P P = traceRoot P l := rfl

#print axioms XuGap.OriginalMeasure.Occupied.traceProducts_nn
#print axioms XuGap.OriginalMeasure.Occupied.traceRadicals_nn
#print axioms XuGap.OriginalMeasure.Occupied.traceProducts_step
#print axioms XuGap.OriginalMeasure.Occupied.trace_to_first
#print axioms XuGap.OriginalMeasure.Occupied.trace_single

end XuGap.OriginalMeasure.Occupied
