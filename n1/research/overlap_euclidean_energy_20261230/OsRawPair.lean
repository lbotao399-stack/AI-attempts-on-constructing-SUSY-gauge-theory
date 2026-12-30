import OsFlip
import OsPrepend
import OsOrder

/-!
# Slab adjunction is the ordinary translation identity with no extra permutation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ} {E : Word R} {t : ℝ≥0}

theorem shift_pair (inv : ∀ x w, h (translate M x w) = h w)
    (s : ℝ) (u v w : List L) :
    h (reflected R u ++ (v ++ translate M (time s) w)) =
      h ((reflected R (translate M (time s) u) ++ translate M (time (-s)) v) ++ w) := by
  have e := inv (time (-s)) (reflected R u ++ (v ++ translate M (time s) w))
  have d (x : E4) (a b : List L) : translate M x (a ++ b) =
      translate M x a ++ translate M x b := List.map_append
  rw [d,d,add_shift,← time_add,neg_add_cancel,time_zero,zero_shift] at e
  rw [flip_later,List.append_assoc]
  exact e.symm

theorem adjoint_pair (M : Motion R) (b : Stable R)
    (inv : ∀ x w, h (translate M x w) = h w)
    (E J : Word R) (t : ℝ≥0)
    (j : J.val = reflected R (translate M (time (-(t:ℝ))) E.val)) (u v : Word R) :
    kernel R h (prepend M b J t u) v =
      internal R E.val * kernel R h u (prepend M b E t v) := by
  have a : count R J.val = count R E.val := by
    rw [j,reflected,count_reverse,count_map,count_shift]
  have i : internal R J.val = internal R E.val := by
    rw [j,internal_flip,internal_shift]
  have y : reflected R J.val = translate M (time (-(t:ℝ))) E.val := by
    rw [j,reflect_twice b]
  rw [kernel,kernel,prepend_val,prepend_val,internal_append,i,internal_shift,
      count_append,count_append,a,count_shift,count_shift,reflect_append,y,
      shift_pair inv]
  rw [show count R E.val + count R u.val + count R v.val =
    count R u.val + (count R E.val + count R v.val) from by omega]
  ring

#print axioms OsReflection.shift_pair
#print axioms OsReflection.adjoint_pair
end OsReflection
