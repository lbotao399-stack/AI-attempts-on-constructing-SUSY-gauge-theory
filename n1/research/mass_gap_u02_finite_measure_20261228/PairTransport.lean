import XuGap.PairSymmetry

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Moving an entire quadratic factor past another preserves orientation
-/

open Equiv
variable {N k r : ℕ} [NeZero N]

def pairSwap (N k : ℕ) [NeZero N] (a b : Fin r) : SlotPerm N :=
  swap (first N k a) (first N k b) * swap (second N k a) (second N k b)

omit [NeZero N] in
theorem swap_injected {f : Fin r → Fin N} (h : Function.Injective f) (a b c : Fin r) :
    swap (f a) (f b) (f c) = f (swap a b c) := by
  by_cases e : c = a
  · subst c
    simp
  by_cases d : c = b
  · subst c
    simp
  rw [swap_apply_of_ne_of_ne (h.ne e) (h.ne d),swap_apply_of_ne_of_ne e d]

variable (h : k + 2*r = N)
include h

theorem pairSwap_prefix (a b : Fin r) (j : Fin k) :
    pairSwap N k a b (posAt N j.val) = posAt N j.val := by
  rw [pairSwap,Perm.mul_apply,swap_apply_of_ne_of_ne
    (prefix_second h j a) (prefix_second h j b),swap_apply_of_ne_of_ne
    (prefix_first h j a) (prefix_first h j b)]

theorem pairSwap_first (a b j : Fin r) :
    pairSwap N k a b (first N k j) = first N k (swap a b j) := by
  rw [pairSwap,Perm.mul_apply,swap_apply_of_ne_of_ne
    (first_second h j a) (first_second h j b),swap_injected (first_injective h)]

theorem pairSwap_second (a b j : Fin r) :
    pairSwap N k a b (second N k j) = second N k (swap a b j) := by
  rw [pairSwap,Perm.mul_apply,swap_injected (second_injective h),
    swap_apply_of_ne_of_ne (first_second h a _).symm (first_second h b _).symm]

theorem pairSwap_orientation (a b : Fin r) :
    orientation (pairSwap N k a b) = 1 := by
  by_cases e : a = b
  · subst b
    simp [pairSwap,orientation]
  rw [pairSwap,orientation_mul,orientation_swap ((first_injective h).ne e),
    orientation_swap ((second_injective h).ne e)]
  norm_num

theorem pairSwap_integrand (A : Kernel N) (f : Rows N k) (a b : Fin r) (i : Fin N → Fin N) :
    integrand A r f (i ∘ pairSwap N k a b) = integrand A r f i := by
  unfold integrand
  rw [singles_fixed f _ (pairSwap_prefix h a b)]
  congr 1
  simp only [pairs,Function.comp_apply,pairSwap_first h,pairSwap_second h]
  exact Equiv.prod_comp (swap a b) (fun j => A (i (first N k j)) (i (second N k j)))

theorem equal_pair_contributions (A : Kernel N) (f : Rows N k) (b : Fin N) (u : Row N)
    (i j : Fin r) :
    alternate (insertion A r f b u (first N k i)) =
      alternate (insertion A r f b u (first N k j)) := by
  have e := reindex_insertion (r := r) A f (pairSwap N k i j) b u (first N k i)
    (fun a => by rw [pairSwap_orientation h,one_mul,pairSwap_integrand h])
  rwa [pairSwap_first h,swap_apply_left] at e

#print axioms XuGap.OriginalMeasure.swap_injected
#print axioms XuGap.OriginalMeasure.pairSwap_prefix
#print axioms XuGap.OriginalMeasure.pairSwap_first
#print axioms XuGap.OriginalMeasure.pairSwap_second
#print axioms XuGap.OriginalMeasure.pairSwap_orientation
#print axioms XuGap.OriginalMeasure.pairSwap_integrand
#print axioms XuGap.OriginalMeasure.equal_pair_contributions

end XuGap.OriginalMeasure
