import XuGap.AppendContact

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Equation contact in the original unnormalized source word

The last two rows are a test and a row of the Majorana matrix.
The subtraction keeps the original order of every other row.
-/

variable {N k r : ℕ} [NeZero N] (A : Kernel N) (f : Rows N k)

theorem alternate_contact (h : k+2*(r+1) = N) (s : Skew A) (b : Fin N) (u : Row N) :
    (∑ j, f j b * alternate (integrand A (r+1) (Function.update f j u))) +
      (r+1 : ℂ) * (2 * alternate (integrand A r (appendRows f u (A b)))) =
      u b * alternate (integrand A (r+1) f) := by
  have e := alternate_contraction (integrand A (r+1) f) b u
  change (∑ a, alternate (insertion A (r+1) f b u a)) = _ at e
  rw [sum_slots h] at e
  simp_rw [prefix_contraction A f h,pair_contraction A f h s] at e
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using e

theorem ordered_contact (h : k+2*(r+1) = N) (s : Skew A) (b : Fin N) (u : Row N) :
    orderedWord N (k+2) A (appendRows f u (A b)) =
      u b * orderedWord N k A f -
      ∑ j, f j b * orderedWord N k A (Function.update f j u) := by
  have e := alternate_contact A f h s b u
  rw [eq_sub_iff_add_eq,add_comm]
  apply mul_right_cancel₀ (factor_ne (r+1))
  have g : k + 2 + 2*r = N := by omega
  rw [add_mul,sum_mul,mul_assoc (u b),← alternate_balance A f h]
  simp_rw [mul_assoc (f _ b),← alternate_balance A _ h]
  rw [alternate_balance A _ g] at e
  rw [factor_next,← e]
  ring

theorem ordered_contact_two (h : 2*(r+1) = N) (s : Skew A) (b : Fin N) (u : Row N) :
    orderedWord N 2 A (appendRows (k := 0) (fun j => Fin.elim0 j) u (A b)) =
      u b * pfaffianOrdered N A := by
  simpa [pfaffianOrdered] using
    ordered_contact A (k := 0) (fun j => Fin.elim0 j) (r := r) (by omega) s b u

#print axioms XuGap.OriginalMeasure.alternate_contact
#print axioms XuGap.OriginalMeasure.ordered_contact
#print axioms XuGap.OriginalMeasure.ordered_contact_two

end XuGap.OriginalMeasure
