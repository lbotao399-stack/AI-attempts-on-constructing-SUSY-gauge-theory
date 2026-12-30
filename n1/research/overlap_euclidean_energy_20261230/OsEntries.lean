import OsTranslate

/-!
# Reflected translations, including all spin and parity factors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ}

theorem count_shift (M : Motion R) (x : E4) (w : List L) :
    count R (translate M x w) = count R w := by
  induction w with
  | nil => rfl
  | cons a w e =>
    change R.rows (M.move x a) % 2 + count R (translate M x w) = _
    rw [M.rows,e]
    rfl

theorem internal_shift (M : Motion R) (x : E4) (w : List L) :
    internal R (translate M x w) = internal R w := by
  induction w with
  | nil => rfl
  | cons a w e =>
    change sign (R.rows (M.move x a)) * internal R (translate M x w) = _
    rw [M.rows,e]
    rfl

theorem flip_along (M : Motion R) (x : tangent) (w : List L) :
    reflected R (translate M x w) = translate M x (reflected R w) := by
  simp only [reflected,translate,List.map_map,List.map_reverse,Function.comp_def,M.mirror_space]

theorem flip_later (M : Motion R) (t : ℝ) (w : List L) :
    reflected R (translate M (time t) w) = translate M (time (-t)) (reflected R w) := by
  simp only [reflected,translate,List.map_map,List.map_reverse,Function.comp_def,M.mirror_time]

theorem together (r : Regular M h) (x : E4) (u v : List L) :
    h (translate M x u ++ translate M x v) = h (u ++ v) := by
  simpa only [translate,List.map_append] using r.invariant x (u ++ v)

theorem space_pair (r : Regular M h) (x : tangent) (u v : Word R) :
    kernel R h (along M x u) (along M x v) = kernel R h u v := by
  simp only [kernel,along,internal_shift,count_shift,flip_along,together r]

theorem time_pair (r : Regular M h) (t : ℝ≥0) (u v : Word R) :
    kernel R h (later M t u) v = kernel R h u (later M t v) := by
  simp only [kernel,later,internal_shift,count_shift,flip_later]
  have y := together r (time t) (translate M (time (-(t:ℝ))) (reflected R u.val)) v.val
  rw [add_shift,← time_add,add_neg_cancel,time_zero,zero_shift] at y
  rw [y]

#print axioms OsReflection.count_shift
#print axioms OsReflection.internal_shift
#print axioms OsReflection.flip_along
#print axioms OsReflection.flip_later
#print axioms OsReflection.together
#print axioms OsReflection.space_pair
#print axioms OsReflection.time_pair
end OsReflection
