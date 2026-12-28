import XuGap.CoefficientForm

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Positivity of coefficient sums, including the vacuum coordinate
-/

variable {I : Type} [DecidableEq I]

theorem form_empty (F : Ket I) (a : Bra I) :
    formAt F F [] a = (Complex.normSq (F a) : ℂ) := by
  rw [formAt,mul_comm,Complex.mul_conj]

theorem form_nonnegative (F : Ket I) (l : List I) (a : Bra I) :
    0 ≤ (formAt F F l a).re := by
  induction l generalizing a with
  | nil => rw [form_empty,Complex.ofReal_re]; exact Complex.normSq_nonneg _
  | cons i l ih => rw [formAt,Complex.add_re]; exact add_nonneg (ih _) (ih _)

theorem form_radical (F : Ket I) (l : List I) (a : Bra I)
    (h : (formAt F F l a).re = 0) : F a = 0 ∧ ∀ G, formAt F G l a = 0 := by
  induction l generalizing a with
  | nil =>
    rw [form_empty,Complex.ofReal_re,Complex.normSq_eq_zero] at h
    refine ⟨h,fun G => ?_⟩
    rw [formAt,h,map_zero,zero_mul]
  | cons i l ih =>
    rw [formAt,Complex.add_re] at h
    obtain ⟨p,q⟩ := (add_eq_zero_iff_of_nonneg (form_nonnegative F l a)
      (form_nonnegative F l (raw (unitRow i) a))).mp h
    refine ⟨(ih _ p).1,fun G => ?_⟩
    rw [formAt,(ih _ p).2 G,(ih _ q).2 G,add_zero]

theorem form_real (F : Ket I) (l : List I) (a : Bra I) :
    ((formAt F F l a).re : ℂ) = formAt F F l a := by
  induction l generalizing a with
  | nil => rw [form_empty,Complex.ofReal_re]
  | cons i l ih => rw [formAt,Complex.add_re,Complex.ofReal_add,ih,ih]

#print axioms XuGap.OriginalMeasure.Occupied.form_empty
#print axioms XuGap.OriginalMeasure.Occupied.form_nonnegative
#print axioms XuGap.OriginalMeasure.Occupied.form_radical
#print axioms XuGap.OriginalMeasure.Occupied.form_real

end XuGap.OriginalMeasure.Occupied
