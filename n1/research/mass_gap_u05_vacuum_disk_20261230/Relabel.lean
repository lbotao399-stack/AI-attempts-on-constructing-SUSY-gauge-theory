import SeaDisk.OnePair

/-! Moving the differentiated pair past any number of complete pairs preserves the orientation. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r : ℕ}
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix
variable {N : ℕ} [NeZero N]
open Equiv Finset
variable {A B : Kernel N} {f : Rows N k}

def summand (A B : Kernel N) (f : Rows N k) (a : Fin r) (i : Fin N → Fin N) :=
  singles f i * singleChange A B k a i

theorem change_swap (h : k+2*r = N) (A B : Kernel N) (a b : Fin r) (i : Fin N → Fin N) :
    singleChange A B k a (i ∘ pairSwap N k a b) = singleChange A B k b i := by
  unfold singleChange
  conv_rhs => rw [← Equiv.prod_comp (swap a b)]
  apply prod_congr rfl
  intro j _
  have e : swap a b j = b ↔ j = a := by
    conv_lhs => rhs; rw [← swap_apply_left a b]
    exact (swap a b).injective.eq_iff
  simp only [comp_apply,pairSwap_first h,pairSwap_second h,e]

theorem uniform_change (h : k+2*r = N) (A B : Kernel N) (f : Rows N k) (a b : Fin r) :
    alternate (summand A B f a) = alternate (summand A B f b) := by
  rw [reindex_alternate _ (pairSwap N k a b),pairSwap_orientation h,one_mul]
  congr 1
  funext i
  rw [summand,summand,change_swap h,singles_fixed f _ (pairSwap_prefix h a b)]

#print axioms SeaDisk.summand
#print axioms SeaDisk.change_swap
#print axioms SeaDisk.uniform_change

end SeaDisk
end
