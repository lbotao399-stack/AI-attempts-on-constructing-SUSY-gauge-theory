import XuGap.NumberDegree

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Exact number of zero entries on a source-bearing tuple

The count is by occurrence. A simultaneous measurement of all slots
has exactly the nullity many zero entries in each surviving term.
-/

def zeroEntries : List ℝ → ℕ
  | [] => 0
  | s::t => zeroEntries t + if s = 0 then 1 else 0

theorem zeroEntries_pos (t : List ℝ) : 0 < zeroEntries t ↔ hit {0} t := by
  induction t with
  | nil => simp [zeroEntries,hit]
  | cons s t ih =>
    by_cases h : s = 0
    · simp [h,zeroEntries,hit]
    · simp only [zeroEntries,if_neg h,add_zero,ih]
      simp [hit,h,Ne.symm h]

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}

theorem zero_eigen (ha : gaugeDensity β U ≠ 0) (x : Test (Slot n)) (s : ℝ) :
    (x ᵥ* atom U s) ᵥ* atom U 0 =
      (if s = 0 then (1:ℂ) else 0) • (x ᵥ* atom U s) := by
  rw [Matrix.vecMul_vecMul]
  by_cases h : s = 0
  · rw [if_pos h,h,(atom_fibre ha 0).sq,one_smul]
  rw [if_neg h,(atom_fibre ha s).disjoint (atom_fibre ha 0) h,Matrix.vecMul_zero,zero_smul]

theorem tupleMass_count (ha : gaugeDensity β U ≠ 0) (S : Finset ℝ)
    (xs : List (Test (Slot n))) {W : Ket (Slot n)} {k : ℂ}
    (h : numberDegree (atom U 0) W k) (m : List ℝ → ℂ)
    (p : ∀ t, (zeroEntries t : ℂ) = k → m t = 0) :
    tupleMass U S [] xs W m = 0 := by
  induction xs generalizing W k m with
  | nil =>
    rw [tupleMass,show letters ([] : List (Test (Slot n))) = 1 from rfl]
    by_cases a : W 1 = 0
    · rw [a,mul_zero,norm_zero]
    rw [p [] (by rw [h.empty a,zeroEntries,Nat.cast_zero]),zero_mul,norm_zero]
  | cons x xs ih =>
    rw [tupleMass]
    apply sum_eq_zero
    intro s _
    apply ih (h.front_step (zero_eigen ha x s))
    intro t ht
    apply p
    rw [zeroEntries,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact eq_sub_iff_add_eq.mp ht

theorem tupleValue_count (ha : gaugeDensity β U ≠ 0) (S : Finset ℝ)
    (xs : List (Test (Slot n))) {W : Ket (Slot n)} {k : ℂ}
    (h : numberDegree (atom U 0) W k) (m : List ℝ → ℂ)
    (p : ∀ t, (zeroEntries t : ℂ) = k → m t = 0) :
    tupleValue U S [] xs W m = 0 :=
  norm_eq_zero.mp (le_antisymm
    ((tuple_dominated _ _ _ _ _ _).trans_eq (tupleMass_count ha S xs h m p)) (norm_nonneg _))

#print axioms XuGap.OriginalMeasure.Occupied.zeroEntries_pos
#print axioms XuGap.OriginalMeasure.Occupied.zero_eigen
#print axioms XuGap.OriginalMeasure.Occupied.tupleMass_count
#print axioms XuGap.OriginalMeasure.Occupied.tupleValue_count

end XuGap.OriginalMeasure.Occupied
