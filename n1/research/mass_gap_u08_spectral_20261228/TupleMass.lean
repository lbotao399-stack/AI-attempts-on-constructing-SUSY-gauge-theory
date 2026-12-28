import XuGap.OriginalTuple

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Absolute mass of a jointly marked spectral grid

Take the absolute value before adding tuples or integrating links.
An event may impose arbitrary correlations among the marked positions.
-/

variable {n : ℕ} [NeZero n] (U : Config n) (S : Finset ℝ) (l : List (Test (Slot n)))

def tupleMass :
    List (Test (Slot n)) → Ket (Slot n) → (List ℝ → ℂ) → ℝ
  | [], W, m => ‖m [] * W (letters l)‖
  | x::xs, W, m => ∑ s ∈ S, tupleMass xs (front W (x ᵥ* atom U s)) (fun t => m (s::t))

variable (xs : List (Test (Slot n))) (W : Ket (Slot n)) (m : List ℝ → ℂ)

theorem tuple_dominated : ‖tupleValue U S l xs W m‖ ≤ tupleMass U S l xs W m := by
  induction xs generalizing W m with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [tupleValue,tupleMass]
    exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => ih _ _)

theorem tupleMass_nn : 0 ≤ tupleMass U S l xs W m :=
  (norm_nonneg _).trans (tuple_dominated U S l xs W m)

theorem tupleMass_bound {H : ℝ} (h : ∀ t, ‖m t‖ ≤ H) :
    tupleMass U S l xs W m ≤ H * spectralWords U S l xs W := by
  induction xs generalizing W m with
  | nil =>
    rw [tupleMass,spectralWords,norm_mul]
    exact mul_le_mul_of_nonneg_right (h []) (norm_nonneg _)
  | cons x xs ih =>
    rw [tupleMass,spectralWords,mul_sum]
    exact sum_le_sum fun s _ => ih _ (fun t => m (s::t)) (fun t => h (s::t))

theorem tupleMass_empty (h : ∀ t, (∀ s ∈ t, s ∈ S) → m t = 0) :
    tupleMass U S l xs W m = 0 := by
  induction xs generalizing W m with
  | nil => rw [tupleMass,h [] (by simp),zero_mul,norm_zero]
  | cons x xs ih =>
    rw [tupleMass]
    apply sum_eq_zero
    intro s hs
    apply ih
    intro t ht
    exact h (s::t) (by simp only [List.forall_mem_cons]; exact ⟨hs,ht⟩)

theorem tupleMass_partition (p : List ℝ → ℂ)
    (h : ∀ t, ‖m t‖ + ‖p t‖ = 1) :
    tupleMass U S l xs W m + tupleMass U S l xs W p = spectralWords U S l xs W := by
  induction xs generalizing W m p with
  | nil => rw [tupleMass,tupleMass,spectralWords,norm_mul,norm_mul,← add_mul,h,one_mul]
  | cons x xs ih =>
    rw [tupleMass,tupleMass,spectralWords,← sum_add_distrib]
    exact sum_congr rfl fun s _ => ih _ _ _ (fun t => h (s::t))

#print axioms XuGap.OriginalMeasure.Occupied.tuple_dominated
#print axioms XuGap.OriginalMeasure.Occupied.tupleMass_nn
#print axioms XuGap.OriginalMeasure.Occupied.tupleMass_bound
#print axioms XuGap.OriginalMeasure.Occupied.tupleMass_empty
#print axioms XuGap.OriginalMeasure.Occupied.tupleMass_partition

end XuGap.OriginalMeasure.Occupied
