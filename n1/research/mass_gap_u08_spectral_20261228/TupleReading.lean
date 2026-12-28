import XuGap.SpectralWords

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Complex marks on the ordered tuple of heights

The coefficient can depend jointly on all heights. No factorization
of the mark or disjointness of height sets is assumed.
-/

variable {n : ℕ} [NeZero n]

def tupleValue (U : Config n) (S : Finset ℝ) (l : List (Test (Slot n))) :
    List (Test (Slot n)) → Ket (Slot n) → (List ℝ → ℂ) → ℂ
  | [], W, m => m [] * W (letters l)
  | x::xs, W, m => ∑ s ∈ S, tupleValue U S l xs (front W (x ᵥ* atom U s)) (fun t => m (s::t))

theorem tuple_bound (U : Config n) (S : Finset ℝ) (l xs : List (Test (Slot n)))
    (W : Ket (Slot n)) {m : List ℝ → ℂ} {H : ℝ} (h : ∀ t, ‖m t‖ ≤ H) :
    ‖tupleValue U S l xs W m‖ ≤ H * spectralWords U S l xs W := by
  induction xs generalizing W m with
  | nil =>
    rw [tupleValue,spectralWords,norm_mul]
    exact mul_le_mul_of_nonneg_right (h []) (norm_nonneg _)
  | cons x xs ih =>
    rw [tupleValue,spectralWords,mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun s _ => ih _ fun t => h (s :: t))

theorem tuple_add (U : Config n) (S : Finset ℝ) (l xs : List (Test (Slot n)))
    (W : Ket (Slot n)) (m p : List ℝ → ℂ) :
    tupleValue U S l xs W (m+p) = tupleValue U S l xs W m + tupleValue U S l xs W p := by
  induction xs generalizing W m p with
  | nil => rw [tupleValue,tupleValue,tupleValue,Pi.add_apply,add_mul]
  | cons x xs ih =>
    rw [tupleValue,tupleValue,tupleValue,← sum_add_distrib]
    exact sum_congr rfl fun s _ => ih _ (fun t => m (s::t)) (fun t => p (s::t))

theorem tuple_unit {U : Config n} {S : Finset ℝ} (p : Resolves U S)
    (l xs : List (Test (Slot n))) (W : Ket (Slot n)) :
    tupleValue U S l xs W 1 = W (letters (xs ++ l)) := by
  induction xs generalizing W with
  | nil => simp [tupleValue]
  | cons x xs ih =>
    rw [tupleValue,List.cons_append]
    refine Eq.trans ?_ (first_resolve p W x (xs ++ l))
    exact sum_congr rfl fun _ _ => ih _

theorem tuple_complement {U : Config n} {S : Finset ℝ} (p : Resolves U S)
    (l xs : List (Test (Slot n))) (W : Ket (Slot n)) (m : List ℝ → ℂ) :
    tupleValue U S l xs W m + tupleValue U S l xs W (1-m) = W (letters (xs ++ l)) := by
  rw [← tuple_add,add_sub_cancel,tuple_unit p]

#print axioms XuGap.OriginalMeasure.Occupied.tuple_bound
#print axioms XuGap.OriginalMeasure.Occupied.tuple_add
#print axioms XuGap.OriginalMeasure.Occupied.tuple_unit
#print axioms XuGap.OriginalMeasure.Occupied.tuple_complement

end XuGap.OriginalMeasure.Occupied
