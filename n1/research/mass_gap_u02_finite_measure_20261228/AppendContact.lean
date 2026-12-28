import XuGap.PairTransport

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Turning a differentiated pair into the last two source rows
-/

variable {N k r : ℕ}

def appendRows (f : Rows N k) (u v : Row N) : Rows N (k+2) :=
  Fin.addCases f ![u,v]

theorem append_left (f : Rows N k) (u v : Row N) (i : Fin k) :
    appendRows f u v (Fin.castAdd 2 i) = f i := by simp [appendRows]

theorem append_right (f : Rows N k) (u v : Row N) (i : Fin 2) :
    appendRows f u v (Fin.natAdd k i) = ![u,v] i := by simp [appendRows]

variable [NeZero N] (A : Kernel N) (f : Rows N k)

theorem append_product (u v : Row N) (i : Fin N → Fin N) :
    singles (appendRows f u v) i =
      singles f i * (u (i (posAt N k)) * v (i (posAt N (k+1)))) := by
  unfold singles
  rw [Fin.prod_univ_add,Fin.prod_univ_two]
  simp only [append_left,append_right]
  rfl

theorem first_pair (r : ℕ) (i : Fin N → Fin N) :
    pairs A k (r+1) i =
      A (i (posAt N k)) (i (posAt N (k+1))) * pairs A (k+2) r i := by
  unfold pairs
  rw [Fin.prod_univ_succ]
  congr 1
  apply prod_congr rfl
  intro j _
  have e : k+2*j.succ.val = k+2+2*j.val := by
    change k+2*(j.val+1) = _
    omega
  simp only [first,second,e]

theorem prefix_stable (h : k+2*(r+1) = N) (b : Fin N) (i : Fin N → Fin N) :
    singles f (Function.update i (posAt N k) b) = singles f i := by
  apply prod_congr rfl
  intro j _
  rw [Function.update_of_ne (show posAt N j.val ≠ posAt N k from prefix_first h j 0)]

theorem rest_stable (h : k+2*(r+1) = N) (b : Fin N) (i : Fin N → Fin N) :
    pairs A (k+2) r (Function.update i (posAt N k) b) = pairs A (k+2) r i := by
  have t : k+2+2*r = N := by omega
  exact pairs_update A t ⟨k,by omega⟩ b i

theorem first_insert (h : k+2*(r+1) = N) (b : Fin N) (u : Row N) :
    insertion A (r+1) f b u (first N k (0 : Fin (r+1))) =
      integrand A r (appendRows f u (A b)) := by
  funext i
  have ne : posAt N (k+1) ≠ posAt N k := (first_second h 0 0).symm
  have z : first N k (0 : Fin (r+1)) = posAt N k := rfl
  unfold insertion integrand
  rw [z,first_pair,prefix_stable f h,rest_stable A h,append_product,
    Function.update_self,Function.update_of_ne ne]
  ring

theorem pair_contraction (h : k+2*(r+1) = N) (s : Skew A) (b : Fin N) (u : Row N)
    (j : Fin (r+1)) :
    alternate (insertion A (r+1) f b u (first N k j)) +
      alternate (insertion A (r+1) f b u (second N k j)) =
    2 * alternate (integrand A r (appendRows f u (A b))) := by
  rw [second_contraction A f h s j,equal_pair_contributions h A f b u j 0,
    first_insert A f h,two_mul]

#print axioms XuGap.OriginalMeasure.append_left
#print axioms XuGap.OriginalMeasure.append_right
#print axioms XuGap.OriginalMeasure.append_product
#print axioms XuGap.OriginalMeasure.first_pair
#print axioms XuGap.OriginalMeasure.prefix_stable
#print axioms XuGap.OriginalMeasure.rest_stable
#print axioms XuGap.OriginalMeasure.first_insert
#print axioms XuGap.OriginalMeasure.pair_contraction

end XuGap.OriginalMeasure
