import OccupiedCover.LiftCenter
import OccupiedCover.LinkMargins

/-! Record the exact within-block displacement and original fine direction at any translated origin. The physical edge can be recovered across periodic cell boundaries. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)

def offset (l m : ℕ) (o : Index) (x : Site (l*m)) : Site l :=
  fun i => ((x i).val : ℤ) + o i

theorem recover_site (x : Site (l*m)) (i : Fin 4) :
    corner l m o (parent l m o x) i + ((offset l m o x i).val : ZMod (l*m)) = x i := by
  let v : ℤ := (x i).val + o i
  have he : (((((v / l : ℤ) : ZMod m).val : ℤ) : ZMod m)) =
      ((v / l : ℤ) : ZMod m) := by simp
  have ht := times_width he l
  have hv : ((offset l m o x i).val : ℤ) = v % (l : ℤ) := by
    simpa [offset,v] using ZMod.val_intCast (n := l) v
  have ev : ((l:ℤ)*(v/l)-o i+((offset l m o x i).val:ℤ)) = (x i).val := by
    have a := Int.emod_add_mul_ediv v l
    have b : v = (x i).val + o i := rfl
    omega
  simp only [corner,parent]
  rw [Int.cast_sub,ht,← Int.cast_sub,← Int.cast_natCast (R := ZMod (l*m)) (offset l m o x i).val,← Int.cast_add,ev]
  simp

theorem unique_site {x y : Site (l*m)}
    (p : parent l m o x = parent l m o y) (u : offset l m o x = offset l m o y) : x = y := by
  funext i
  calc
    x i = _ := (recover_site o x i).symm
    _ = y i := by rw [p,u,recover_site]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.offset
#print axioms XuGap.Guarded.recover_site
#print axioms XuGap.Guarded.unique_site
