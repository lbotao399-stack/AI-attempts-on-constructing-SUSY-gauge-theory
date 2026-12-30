import FineCoarseCrossing
import ReflectedFineHaar

/-! The actual reflected half variables provide the SAME row/column
functions at each crossing (evaluated on separate carriers x,y), not
merely distinct arbitrary color vectors. Both cyclic planes retained. -/
set_option autoImplicit false
noncomputable section
namespace Step18Aux.Boundary
open Paper Matrix
open scoped BigOperators

theorem reflect_second_crossing {N : ℕ+} (a : Paper.Lattice N) (axis : Fin 4)
    (h : ((fineSite a+unitStep (N:=N*2) axis) axis).val=0 ∨
      ((fineSite a+unitStep (N:=N*2) axis) axis).val=N.val) :
    reflectLink axis (fineSite a+unitStep (N:=N*2) axis,axis)=(fineSite a,axis) := by
  have hf := reflectSite_boundary (N:=N) axis _ h
  simp [reflectLink,hf]

theorem reflect_second_midplane {N : ℕ+} (a : Paper.Lattice N) (axis : Fin 4)
    (h : 2*(a axis).val+2=N.val) :
    reflectLink axis (fineSite a+unitStep (N:=N*2) axis,axis)=(fineSite a,axis) := by
  apply reflect_second_crossing
  right
  rw [val_shift_normal (N:=N),fineSite_val]
  rw [Nat.mod_eq_of_lt (by have := N.pos; omega)]
  omega

theorem reflect_second_wrap {N : ℕ+} (a : Paper.Lattice N) (axis : Fin 4)
    (h : (a axis).val+1=N.val) :
    reflectLink axis (fineSite a+unitStep (N:=N*2) axis,axis)=(fineSite a,axis) := by
  apply reflect_second_crossing
  left
  rw [val_shift_normal (N:=N),fineSite_val]
  rw [show 2*(a axis).val+1+1=N.val*2 by omega,Nat.mod_self]

def midplaneRow {N : ℕ+} (a : Paper.Lattice N) (axis : Fin 4)
    (h : 2*(a axis).val+2=N.val) (x : PField N axis) (i c : Fin 3) : ℂ :=
  adjoint (x ⟨⟨(fineSite a,axis),by rw [(crossing_midplane_tags a axis h).1]; decide⟩,
    (crossing_midplane_tags a axis h).1⟩) i c

def wrapColumn {N : ℕ+} (a : Paper.Lattice N) (axis : Fin 4)
    (h : (a axis).val+1=N.val) (x : PField N axis) (c j : Fin 3) : ℂ :=
  adjoint (x ⟨⟨(fineSite a+unitStep (N:=N*2) axis,axis),by rw [(crossing_wrap_tags a axis h).2]; decide⟩,
    (crossing_wrap_tags a axis h).2⟩) c j

theorem merge_midplane_links {N : ℕ+} (a : Paper.Lattice N) (axis : Fin 4)
    (h : 2*(a axis).val+2=N.val) (G : BField N axis) (x y : PField N axis) :
    let p : PLinks N axis := ⟨⟨(fineSite a,axis),by rw [(crossing_midplane_tags a axis h).1]; decide⟩,
      (crossing_midplane_tags a axis h).1⟩
    let U := merge G x (reflectHalf N axis y)
    U (fineSite a,axis)=x p ∧
      U (fineSite a+unitStep (N:=N*2) axis,axis)=(y p)⁻¹ := by
  dsimp only
  rw [merge_plus _ _ _ _ (crossing_midplane_tags a axis h).1,
    merge_minus _ _ _ _ (crossing_midplane_tags a axis h).2,reflectHalf_apply]
  simp only [if_true,true_and]
  congr 2
  apply Subtype.ext
  apply Subtype.ext
  exact reflect_second_midplane a axis h

theorem merge_wrap_links {N : ℕ+} (a : Paper.Lattice N) (axis : Fin 4)
    (h : (a axis).val+1=N.val) (G : BField N axis) (x y : PField N axis) :
    let p : PLinks N axis := ⟨⟨(fineSite a+unitStep (N:=N*2) axis,axis),by rw [(crossing_wrap_tags a axis h).2]; decide⟩,
      (crossing_wrap_tags a axis h).2⟩
    let U := merge G x (reflectHalf N axis y)
    U (fineSite a+unitStep (N:=N*2) axis,axis)=x p ∧
      U (fineSite a,axis)=(y p)⁻¹ := by
  dsimp only
  rw [merge_plus _ _ _ _ (crossing_wrap_tags a axis h).2,
    merge_minus _ _ _ _ (crossing_wrap_tags a axis h).1,reflectHalf_apply]
  simp only [if_true,true_and]
  congr 2
  apply Subtype.ext
  apply Subtype.ext
  change reflectLink axis (fineSite a,axis)=(fineSite a+unitStep (N:=N*2) axis,axis)
  calc
    _=reflectLink axis (reflectLink axis (fineSite a+unitStep (N:=N*2) axis,axis)) :=
      congrArg (reflectLink axis) (reflect_second_wrap a axis h).symm
    _=_ := reflectLink_twice axis _

/-- Internal crossing, row index i in plus half, j in reflected minus.
Actual coarse transporter (same physical color basis on midpoint)
is precisely the required complex cross Gram, x and y unrelated. -/
theorem actual_midplane_cross_gram {N : ℕ+} (a : Paper.Lattice N) (axis : Fin 4)
    (h : 2*(a axis).val+2=N.val) (G : BField N axis) (x y : PField N axis) (i j : Fin 3) :
    adjoint (fermionLinks (merge G x (reflectHalf N axis y)) (a,axis)) i j =
      ∑ c, midplaneRow a axis h x i c * star (midplaneRow a axis h y j c) := by
  have hh := merge_midplane_links a axis h G x y
  rw [fermion_cross_color]
  apply Finset.sum_congr rfl
  intro c _
  simp only [forwardColor,backwardColor,hh.1,hh.2,inv_inv,midplaneRow]

/-- Wrap crossing: path goes from reflected negative to positive. Same
common column basis, with the inverse on the first edge. -/
theorem actual_wrap_cross_gram {N : ℕ+} (a : Paper.Lattice N) (axis : Fin 4)
    (h : (a axis).val+1=N.val) (G : BField N axis) (x y : PField N axis) (i j : Fin 3) :
    adjoint (fermionLinks (merge G x (reflectHalf N axis y)) (a,axis)) i j =
      ∑ c, star (wrapColumn a axis h y c i) * wrapColumn a axis h x c j := by
  have hh := merge_wrap_links a axis h G x y
  unfold fermionLinks
  rw [hh.1,hh.2,adjoint_mul,Matrix.mul_apply,adjoint_inv_eq_star]
  apply Finset.sum_congr rfl
  intro c _
  simp [wrapColumn,Matrix.star_apply]

#print axioms reflect_second_midplane
#print axioms reflect_second_wrap
#print axioms merge_midplane_links
#print axioms merge_wrap_links
#print axioms actual_midplane_cross_gram
#print axioms actual_wrap_cross_gram
end Step18Aux.Boundary
