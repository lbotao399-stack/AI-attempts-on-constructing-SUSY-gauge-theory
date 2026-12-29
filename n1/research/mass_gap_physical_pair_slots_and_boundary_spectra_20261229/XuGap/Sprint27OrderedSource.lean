import XuGap.Sprint27TagTransport
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Module

/-! # Reading all increasing words of a finite source, including zero degree -/
noncomputable section
namespace XuGap.Sprint27
open ExteriorAlgebra

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def reader (ds : List (Module.Dual ℂ V)) : Grass V →ₗ[ℂ] ℂ :=
  algebraMapInv.toLinearMap.comp (cuts ds)

theorem reader_eq (ds : List (Module.Dual ℂ V)) (p : Grass V) :
    reader ds p = coeff ds p := rfl

theorem coeff_add (ds : List (Module.Dual ℂ V)) (p q : Grass V) :
    coeff ds (p + q) = coeff ds p + coeff ds q := map_add (reader ds) p q

theorem coeff_smul (ds : List (Module.Dual ℂ V)) (a : ℂ) (p : Grass V) :
    coeff ds (a • p) = a * coeff ds p := map_smul (reader ds) a p

theorem coeff_cons (d : Module.Dual ℂ V) (ds : List (Module.Dual ℂ V)) (p : Grass V) :
    coeff (d :: ds) p = coeff ds (cut d p) := rfl

theorem coeff_nil_letter (v : V) (p : Grass V) : coeff [] (ι ℂ v * p) = 0 := by
  change algebraMapInv (ι ℂ v * p) = 0
  simp [algebraMapInv]

variable {I : Type} [LinearOrder I]

def coord (i : I) : Module.Dual ℂ (I → ℂ) := LinearMap.proj i

def basisLetter (i : I) : I → ℂ := Pi.single i 1

def word : List I → Grass (I → ℂ)
  | [] => 1
  | i :: l => ι ℂ (basisLetter i) * word l

theorem coord_basis (i j : I) : coord i (basisLetter j) = if j = i then 1 else 0 := by
  change (Pi.single j (1:ℂ) : I → ℂ) i = _
  simp [Pi.single_apply, eq_comm]

theorem cut_absent (i : I) (l : List I) (h : i ∉ l) :
    cut (coord i) (word l) = 0 := by
  induction l with
  | nil => simp [word, cut]
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [word, cut_letter, coord_basis, if_neg (Ne.symm h.1), zero_smul, ih h.2,
      mul_zero, sub_zero]

theorem leftover (j : I) (l : List I) (h : j ∉ l) (p : Grass (I → ℂ)) :
    coeff (l.map coord) (ι ℂ (basisLetter j) * p) = 0 := by
  induction l generalizing p with
  | nil => exact coeff_nil_letter _ _
  | cons i l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.map_cons, coeff_cons, cut_letter, coord_basis, if_neg h.1, zero_smul, zero_sub,
      ← reader_eq, map_neg, reader_eq, ih h.2, neg_zero]

/-- Every increasing monomial is detected exactly, with no degree cutoff. -/
theorem coeff_word (l r : List I) (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·)) :
    coeff (l.map coord) (word r) = if l = r then 1 else 0 := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact (map_one algebraMapInv).trans (if_pos rfl).symm
    | cons j r => rw [if_neg (by simp), word, List.map_nil, coeff_nil_letter]
  | cons i l ih =>
    cases r with
    | nil =>
      rw [if_neg (by simp), List.map_cons, coeff_cons, cut_absent i [] (by simp),
        ← reader_eq, map_zero]
    | cons j r =>
      rw [List.pairwise_cons] at hl hr
      rcases lt_trichotomy i j with h|h|h
      · have hn : i ∉ j :: r := by
          intro m
          rcases List.mem_cons.mp m with a|a
          · exact h.ne a
          · exact (not_lt_of_ge h.le) (hr.1 i a)
        rw [if_neg (by simp [h.ne]), List.map_cons, coeff_cons, cut_absent _ _ hn,
          ← reader_eq, map_zero]
      · subst j
        have hn : i ∉ r := fun m => lt_irrefl i (hr.1 i m)
        rw [List.map_cons, coeff_cons, word, cut_letter, coord_basis, if_pos rfl, one_smul,
          cut_absent _ _ hn, mul_zero, sub_zero, ih r hl.2 hr.2]
        simp
      · have hn : j ∉ i :: l := by
          intro m
          rcases List.mem_cons.mp m with a|a
          · exact h.ne a
          · exact (not_lt_of_ge h.le) (hl.1 j a)
        rw [if_neg (by simp [h.ne']), word, leftover _ _ hn]

variable [Fintype I]

/-- The complete ordinary source from its increasing coefficients. -/
def assemble (f : List I → ℂ) : Grass (I → ℂ) :=
  ∑ s : Finset I, f (s.sort (· ≤ ·)) • word (s.sort (· ≤ ·))

theorem coeff_assemble (f : List I → ℂ) (s : Finset I) :
    coeff ((s.sort (· ≤ ·)).map coord) (assemble f) = f (s.sort (· ≤ ·)) := by
  rw [← reader_eq, assemble, map_sum]
  refine Finset.sum_eq_single s ?_ ?_ |>.trans ?_
  · intro t _ h
    have hn : s.sort (· ≤ ·) ≠ t.sort (· ≤ ·) := by
      intro e
      exact h (by simpa using congrArg List.toFinset e.symm)
    rw [reader_eq, coeff_smul, coeff_word _ _ s.sort_sorted_lt t.sort_sorted_lt,
      if_neg hn, mul_zero]
  · simp
  · rw [reader_eq, coeff_smul, coeff_word _ _ s.sort_sorted_lt s.sort_sorted_lt,
      if_pos rfl, mul_one]

theorem empty_assemble (f : List I → ℂ) : coeff [] (assemble f) = f [] := by
  simpa using coeff_assemble f ∅

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.reader_eq
#print axioms XuGap.Sprint27.coeff_add
#print axioms XuGap.Sprint27.coeff_smul
#print axioms XuGap.Sprint27.coeff_cons
#print axioms XuGap.Sprint27.coeff_nil_letter
#print axioms XuGap.Sprint27.coord_basis
#print axioms XuGap.Sprint27.cut_absent
#print axioms XuGap.Sprint27.leftover
#print axioms XuGap.Sprint27.coeff_word
#print axioms XuGap.Sprint27.coeff_assemble
#print axioms XuGap.Sprint27.empty_assemble
