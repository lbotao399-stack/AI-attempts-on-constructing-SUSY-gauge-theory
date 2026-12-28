import XuGap.PairRadicals
import XuGap.WordPairSquare

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The original-coordinate trace on one side of a positive assignment

Taking the trace before the square root avoids an extra count
of coordinate rows.
-/

variable {n : ℕ}

abbrev PairData (n : ℕ) := List (Line n) → ℝ

def slotTrace (P : PairData n) (l : List (Line n)) :=
  ∑ i : Slot n, P (coordinate i :: l)

def pairedRoot (P Q : PairData n) (l : List (Line n)) :=
  assign l (fun a b => Real.sqrt (P a * Q b))

def traceRoot (P : PairData n) (l : List (Line n)) :=
  pairedRoot (slotTrace P) P l + pairedRoot P (slotTrace P) l

theorem slotTrace_nn {P : PairData n} (p : ∀ l, 0 ≤ P l) (l : List (Line n)) :
    0 ≤ slotTrace P l :=
  sum_nonneg fun _ _ => p _

theorem pairedRoot_nn (P Q : PairData n) (l : List (Line n)) : 0 ≤ pairedRoot P Q l :=
  split_nonneg _ _ fun _ _ => Real.sqrt_nonneg _

theorem traceRoot_nn (P : PairData n) (l : List (Line n)) : 0 ≤ traceRoot P l :=
  add_nonneg (pairedRoot_nn _ _ _) (pairedRoot_nn _ _ _)

theorem trace_distribution (P : PairData n) (l : List (Line n)) :
    ∑ i : Slot n, assign (coordinate i :: l) (fun a b => P a * P b) =
      assign l (fun a b => slotTrace P a * P b) + assign l (fun a b => P a * slotTrace P b) := by
  simp only [assign_cons,sum_add_distrib]
  rw [split_finite_sum l (fun i a b => P (coordinate i :: a) * P b),
    split_finite_sum l (fun i a b => P a * P (coordinate i :: b))]
  simp only [slotTrace,Finset.sum_mul,Finset.mul_sum]

theorem paired_radical {P Q : PairData n} (p : ∀ l, 0 ≤ P l) (q : ∀ l, 0 ≤ Q l)
    (l : List (Line n)) :
    Real.sqrt (assign l (fun a b => P a * Q b)) ≤ pairedRoot P Q l :=
  split_radical _ _ fun a b => mul_nonneg (p a) (q b)

theorem trace_radical {P : PairData n} (p : ∀ l, 0 ≤ P l) (l : List (Line n)) :
    Real.sqrt (∑ i : Slot n, assign (coordinate i :: l) (fun a b => P a * P b)) ≤
      traceRoot P l := by
  rw [trace_distribution]
  have q := slotTrace_nn p
  exact (radical_subadditive (split_nonneg l _ fun a b => mul_nonneg (q a) (p b))
    (split_nonneg l _ fun a b => mul_nonneg (p a) (q b))).trans
      (add_le_add (paired_radical q p l) (paired_radical p q l))

#print axioms XuGap.OriginalMeasure.Occupied.slotTrace_nn
#print axioms XuGap.OriginalMeasure.Occupied.pairedRoot_nn
#print axioms XuGap.OriginalMeasure.Occupied.traceRoot_nn
#print axioms XuGap.OriginalMeasure.Occupied.trace_distribution
#print axioms XuGap.OriginalMeasure.Occupied.paired_radical
#print axioms XuGap.OriginalMeasure.Occupied.trace_radical

end XuGap.OriginalMeasure.Occupied
