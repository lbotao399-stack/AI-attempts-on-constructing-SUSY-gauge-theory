import GroupedPaths.RouteCancel

/-! In the ordered canonical lift only the later axes of the first word cross the current axis of the second. The bound retains the two separate first moments. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851

def orderedAxes (z : LiftVector) : List (Fin 4) → List Step
  | [] => []
  | j::l => axisRoute j (z j) ++ orderedAxes z l

def crossings (z w : LiftVector) : List (Fin 4) → ℕ
  | [] => 0
  | j::l => (orderedAxes z l).length * (w j).natAbs + crossings z w l

theorem prefix_axis (p q r : List Step) (j : Fin 4) (v w : ℤ) {m : ℕ}
    (h : Sorts (p ++ q) r m) :
    Sorts ((axisRoute j v ++ p) ++ (axisRoute j w ++ q)) (axisRoute j (v+w) ++ r)
      (p.length * w.natAbs + m) := by
  have b := ((Sorts.block p (axisRoute j w)).right q).left (axisRoute j v)
  have a := (axis_add j v w).right (p ++ q)
  have c := h.left (axisRoute j (v+w))
  rw [List.append_assoc] at a
  rw [List.append_assoc p, List.append_assoc (axisRoute j w),
    show (axisRoute j w).length = w.natAbs by simp [axisRoute]] at b
  rw [List.append_assoc]
  simpa only [zero_add] using b.then_do (a.then_do c)

theorem sort_axes (z w : LiftVector) (l : List (Fin 4)) :
    Sorts (orderedAxes z l ++ orderedAxes w l) (orderedAxes (z+w) l) (crossings z w l) := by
  induction l with
  | nil => exact Sorts.same []
  | cons j l ih => exact prefix_axis _ _ _ j (z j) (w j) ih

theorem crossings_le (z w : LiftVector) (l : List (Fin 4)) :
    crossings z w l ≤ (orderedAxes z l).length * (orderedAxes w l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons j l ih =>
    simp only [crossings, orderedAxes, List.length_append]
    rw [show (axisRoute j (w j)).length = (w j).natAbs by simp [axisRoute],
      add_mul, mul_add (orderedAxes z l).length]
    exact (Nat.add_le_add_left ih _).trans (Nat.le_add_left _ _)

theorem axes_eq (z : LiftVector) : orderedAxes z [0,1,2,3] = canonicalRoute z := by
  simp [orderedAxes,canonicalRoute,List.append_assoc]

theorem sort_lifts (z w : LiftVector) :
    ∃ t : Chain (canonicalRoute z ++ canonicalRoute w) (canonicalRoute (z+w)),
      chainSwaps t = crossings z w [0,1,2,3] := by
  have h := sort_axes z w [0,1,2,3] []
  rw [List.append_nil, List.append_nil, axes_eq, axes_eq, axes_eq] at h
  exact h

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.orderedAxes
#print axioms XuGap.GroupedPaths.crossings
#print axioms XuGap.GroupedPaths.prefix_axis
#print axioms XuGap.GroupedPaths.sort_axes
#print axioms XuGap.GroupedPaths.crossings_le
#print axioms XuGap.GroupedPaths.axes_eq
#print axioms XuGap.GroupedPaths.sort_lifts
