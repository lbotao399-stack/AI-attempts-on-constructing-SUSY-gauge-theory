import TargetLocalWard.Field

/-! One Pauli direction with arbitrary coefficients along links. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
def axis (a : Fin 3) : Line N →L[ℝ] Frame N :=
  ContinuousLinearMap.pi fun b => if a = b then ContinuousLinearMap.id ℝ (Line N) else 0

theorem axis_apply (a b : Fin 3) (u : Line N) :
    axis a u b = if a = b then u else 0 := by
  by_cases h : a = b <;> simp [axis,h]

theorem sum_axis (x : Frame N) : ∑ a, axis a (x a) = x := by
  funext b
  simp [Finset.sum_apply,axis_apply]

theorem turn_axis (a b : Fin 3) (u : Line N) :
    turn a (axis b u) = if a = b then axis b u else -axis b u := by
  split <;> rename_i h
  · subst b
    funext i e
    by_cases g : a = i <;> simp [turn_apply,reflectAxis,g,axis_apply]
  · funext i e
    by_cases g : b = i
    · subst i
      simp [turn_apply,reflectAxis,h]
    · simp [turn_apply,axis_apply,g,reflectAxis]

theorem links_axis (a : Fin 3) (u : Line N) (e : Edge N) :
    links (axis a u) e = arc a (u e) := by
  fin_cases a <;> simp [links,axis_apply,arc_zero]

end
end TargetLocalWard

#print axioms TargetLocalWard.axis
#print axioms TargetLocalWard.axis_apply
#print axioms TargetLocalWard.sum_axis
#print axioms TargetLocalWard.turn_axis
#print axioms TargetLocalWard.links_axis
