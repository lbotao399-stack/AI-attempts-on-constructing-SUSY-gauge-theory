import PhysicalWindows.Midpoint

/-! Lift the same coarse torus displacement for both endpoints. The two remainders differ by at most one less than the cell width, even at a seam. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open WindowJets ActualPhysicalWindowResidual851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)

theorem rise (x y : Site (l*m)) (r : Index)
    (e : torusShift (parent l m o x) r = parent l m o y) :
    torusShift x (fun k => (l:ℤ)*r k +
      ((Guarded.offset l m o y k).val-(Guarded.offset l m o x k).val)) = y := by
  funext k
  have h : (((parent l m o x k).val + r k : ℤ) : ZMod m) =
      (((parent l m o y k).val:ℤ) : ZMod m) := by
    simpa [torusShift] using congrFun e k
  have v := times_width h l
  have c : corner l m o (parent l m o x) k + ((l:ℤ)*r k : ℤ) =
      corner l m o (parent l m o y) k := by
    simp only [corner, ← Int.cast_add]
    rw [show (l:ℤ)*(parent l m o x k).val - o k + l*r k =
         l*((parent l m o x k).val + r k)-o k by ring,
      Int.cast_sub,Int.cast_sub,v]
  have a := Guarded.recover_site o x k
  have b := Guarded.recover_site o y k
  simp only [torusShift,Int.cast_add,Int.cast_sub,Int.cast_natCast]
  rw [← a,← b,← c]
  abel

theorem fiber_distance (x y : Site (l*m)) :
    nativeSupDist x y ≤ l*nativeSupDist (parent l m o x) (parent l m o y)+(l-1) := by
  obtain ⟨r,e,h⟩ := nativeSupSpec (parent l m o x) (parent l m o y)
  apply distance_le (rise o x y r e)
  intro k
  rw [Nat.cast_add,Nat.cast_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h k) (Int.natCast_nonneg _)
  have u := ZMod.val_lt (Guarded.offset l m o x k)
  have v := ZMod.val_lt (Guarded.offset l m o y k)
  rw [abs_le]
  omega

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.rise
#print axioms XuGap.PhysicalWindows.fiber_distance
