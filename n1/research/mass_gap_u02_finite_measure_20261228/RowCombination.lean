import XuGap.OrderedContact

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Arbitrary combinations of equation rows including saturated top words
-/

variable {N k r : ℕ} [NeZero N] (A : Kernel N) (f : Rows N k)

theorem combine_alternate (u z : Row N) :
    alternate (integrand A r (appendRows f u (z ᵥ* A))) =
      ∑ b, z b * alternate (integrand A r (appendRows f u (A b))) := by
  unfold alternate
  simp_rw [mul_sum]
  rw [sum_comm (γ := Fin N)]
  apply sum_congr rfl
  intro π _
  simp only [integrand,append_product,Matrix.vecMul,dotProduct]
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro b _
  ring

theorem combine_ordered (h : k+2*(r+1) = N) (u z : Row N) :
    orderedWord N (k+2) A (appendRows f u (z ᵥ* A)) =
      ∑ b, z b * orderedWord N (k+2) A (appendRows f u (A b)) := by
  have g : k+2+2*r = N := by omega
  simp_rw [ordered_balance A _ g,← mul_div_assoc]
  rw [← sum_div,combine_alternate]

theorem word_empty_degree (h : ¬ (k ≤ N ∧ (N-k)%2 = 0)) :
    orderedWord N k A f = 0 := by
  simp only [orderedWord,dif_neg (NeZero.ne N),if_neg h]

theorem top_contraction (f : Rows N N) (b : Fin N) (u : Row N) :
    (∑ j, f j b * orderedWord N N A (Function.update f j u)) =
      u b * orderedWord N N A f := by
  have h : N+2*0 = N := by omega
  have e := alternate_contraction (integrand A 0 f) b u
  change (∑ a, alternate (insertion A 0 f b u a)) = _ at e
  rw [sum_slots h] at e
  simp_rw [prefix_contraction A f h] at e
  simpa only [alternate_balance A _ h,factor,pow_zero,Nat.factorial_zero,Nat.cast_one,
    mul_one,Finset.univ_eq_empty,Finset.sum_empty,add_zero] using e

theorem ordered_contact_all (s : Skew A) (b : Fin N) (u : Row N) :
    orderedWord N (k+2) A (appendRows f u (A b)) =
      u b * orderedWord N k A f -
      ∑ j, f j b * orderedWord N k A (Function.update f j u) := by
  by_cases hs : k+2 ≤ N ∧ (N-(k+2))%2 = 0
  · exact ordered_contact A f (r := (N-(k+2))/2) (by omega) s b u
  rw [word_empty_degree A _ hs]
  by_cases t : k = N
  · subst k
    rw [top_contraction,sub_self]
  have d : ¬ (k ≤ N ∧ (N-k)%2 = 0) := by omega
  simp [word_empty_degree A _ d]

theorem combine_all (u z : Row N) :
    orderedWord N (k+2) A (appendRows f u (z ᵥ* A)) =
      ∑ b, z b * orderedWord N (k+2) A (appendRows f u (A b)) := by
  by_cases hs : k+2 ≤ N ∧ (N-(k+2))%2 = 0
  · exact combine_ordered A f (r := (N-(k+2))/2) (by omega) u z
  simp [word_empty_degree A _ hs]

theorem contact_all (s : Skew A) (u z : Row N) :
    orderedWord N (k+2) A (appendRows f u (z ᵥ* A)) =
      (z ⬝ᵥ u) * orderedWord N k A f -
      ∑ j, (z ⬝ᵥ f j) * orderedWord N k A (Function.update f j u) := by
  rw [combine_all]
  simp_rw [ordered_contact_all A f s,mul_sub,mul_sum]
  rw [sum_sub_distrib,sum_comm (s := (univ : Finset (Fin N))) (t := (univ : Finset (Fin k)))]
  simp only [dotProduct,sum_mul,mul_assoc]

theorem zero_last_all (u : Row N) :
    orderedWord N (k+2) A (appendRows f u 0) = 0 := by
  simpa using combine_all A f u 0

theorem kernel_contact (s : Skew A) (z : Row N) (hz : z ᵥ* A = 0) (u : Row N) :
    (z ⬝ᵥ u) * orderedWord N k A f =
      ∑ j, (z ⬝ᵥ f j) * orderedWord N k A (Function.update f j u) := by
  have e := contact_all A f s u z
  rw [hz,zero_last_all] at e
  exact sub_eq_zero.mp e.symm

#print axioms XuGap.OriginalMeasure.combine_alternate
#print axioms XuGap.OriginalMeasure.combine_ordered
#print axioms XuGap.OriginalMeasure.word_empty_degree
#print axioms XuGap.OriginalMeasure.top_contraction
#print axioms XuGap.OriginalMeasure.ordered_contact_all
#print axioms XuGap.OriginalMeasure.combine_all
#print axioms XuGap.OriginalMeasure.contact_all
#print axioms XuGap.OriginalMeasure.zero_last_all
#print axioms XuGap.OriginalMeasure.kernel_contact

end XuGap.OriginalMeasure
