import XuGap.LinearRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Source order, repeated rows and dependence
-/

open Equiv Function
variable {N k r : ℕ} [NeZero N] (A : Kernel N) (f : Rows N k)

def prefixSwap (N : ℕ) [NeZero N] (a b : Fin k) : SlotPerm N :=
  swap (posAt N a.val) (posAt N b.val)

theorem prefix_swap_pairs (h : k + 2*r = N) (a b : Fin k) (i : Fin N → Fin N) :
    pairs A k r (i ∘ prefixSwap N a b) = pairs A k r i := by
  apply prod_congr rfl
  intro j _
  simp only [Function.comp_apply,prefixSwap,
    swap_apply_of_ne_of_ne (Ne.symm (prefix_first h a j)) (Ne.symm (prefix_first h b j)),
    swap_apply_of_ne_of_ne (Ne.symm (prefix_second h a j)) (Ne.symm (prefix_second h b j))]

theorem prefix_swap_singles (h : k + 2*r = N) (a b : Fin k) (e : f a = f b)
    (i : Fin N → Fin N) : singles f (i ∘ prefixSwap N a b) = singles f i := by
  unfold singles
  conv_rhs => rw [← Equiv.prod_comp (swap a b) (fun j => f j (i (posAt N j.val)))]
  apply prod_congr rfl
  intro j _
  have t : prefixSwap N a b (posAt N j.val) = posAt N (swap a b j).val :=
    swap_injected (prefix_injective h) a b j
  have u : f j = f (swap a b j) := by
    by_cases ha : j = a
    · subst j; simpa using e
    by_cases hb : j = b
    · subst j; simpa using e.symm
    rw [swap_apply_of_ne_of_ne ha hb]
  rw [Function.comp_apply,t,u]

theorem repeated_word (a b : Fin k) (e : f a = f b) (hne : a ≠ b) :
    orderedWord N k A f = 0 := by
  by_cases hs : k ≤ N ∧ (N-k)%2 = 0
  · let r := (N-k)/2
    have h : k + 2*r = N := by unfold r; omega
    have ho : orientation (prefixSwap N a b) = -1 :=
      orientation_swap ((prefix_injective h).ne hne)
    have t := reindex_alternate (integrand A r f) (prefixSwap N a b)
    have g : (fun i => integrand A r f (i ∘ prefixSwap N a b)) = integrand A r f := by
      funext i
      rw [integrand,prefix_swap_singles _ h _ _ e,prefix_swap_pairs _ h]
      rfl
    rw [g,ho,neg_one_mul] at t
    have q : (2:ℂ) * alternate (integrand A r f) = 0 := by
      rw [two_mul,← neg_eq_iff_add_eq_zero,t.symm]
    rw [ordered_balance A f h,(mul_eq_zero.mp q).resolve_left (by norm_num),zero_div]
  exact word_empty_degree A _ hs

def alternatingWord {N : ℕ} [NeZero N] (A : Kernel N) (k : ℕ) :
    AlternatingMap ℂ (Row N) ℂ (Fin k) where
  toMultilinearMap := linearWord A k
  map_eq_zero_of_eq' := repeated_word A

theorem alternating_apply : alternatingWord A k f = orderedWord N k A f := rfl

theorem dependent_word (h : ¬ LinearIndependent ℂ f) : orderedWord N k A f = 0 :=
  (alternatingWord A k).map_linearDependent f h

theorem permuted_word (σ : SlotPerm k) :
    orderedWord N k A (f ∘ σ) = Perm.sign σ • orderedWord N k A f :=
  (alternatingWord A k).map_perm f σ

#print axioms XuGap.OriginalMeasure.prefix_swap_pairs
#print axioms XuGap.OriginalMeasure.prefix_swap_singles
#print axioms XuGap.OriginalMeasure.repeated_word
#print axioms XuGap.OriginalMeasure.alternating_apply
#print axioms XuGap.OriginalMeasure.dependent_word
#print axioms XuGap.OriginalMeasure.permuted_word

end XuGap.OriginalMeasure
