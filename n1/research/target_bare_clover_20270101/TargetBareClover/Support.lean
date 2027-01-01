import TargetBareClover.Pulse

/-! The chosen positive outer edge occurs in just one outgoing signed two-step path. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

def height (y : Point) : ℤ := ∑ i, y i

theorem level (y : Point) (k : Fin 4) :
    height (y + Pi.single k 1) = height y + 1 ∧
    height (y - Pi.single k 1) = height y - 1 := by
  simp [height,Finset.sum_add_distrib,Finset.sum_sub_distrib,Pi.single_apply]

theorem outside_center (i j k : Fin 4) (g : SU2) (s : Bool) :
    edge (pulse i j g) 1 k s = 1 := by
  have h : (1 : Point) ≠ 1 + Pi.single i 1 := by
    intro e
    have := congrArg height e
    rw [(level _ _).1] at this
    omega
  have d : (1 : Point) - Pi.single k 1 ≠ 1 + Pi.single i 1 := by
    intro e
    have := congrArg height e
    rw [(level _ _).2,(level _ _).1] at this
    omega
  cases s <;> simp [edge,pulse,outer,h,d]

theorem backwards (i k l : Fin 4) (s : Bool) :
    (1 : Point) + displacement k s - Pi.single l 1 ≠ 1 + Pi.single i 1 := by
  intro e
  have u := congrArg height e
  rw [(level _ _).2,(level 1 i).1] at u
  cases s
  · change height (1 + -Pi.single k 1) - 1 = _ at u
    rw [← sub_eq_add_neg,(level _ _).2] at u
    omega
  · change height (1 + Pi.single k 1) - 1 = _ at u
    rw [(level _ _).1] at u
    omega

theorem single_head (i k : Fin 4) (s : Bool) :
    displacement k s = Pi.single i 1 ↔ k = i ∧ s = true := by
  constructor
  · intro e
    have u := congrFun e i
    by_cases h : k = i
    · subst k
      cases s <;> simp [displacement] at u ⊢
    · cases s <;> simp [displacement,Ne.symm h] at u
  · rintro ⟨rfl,rfl⟩
    rfl

theorem pulse_path (i j k l : Fin 4) (g : SU2) (s t : Bool) :
    path (pulse i j g) k l s t =
    if (k = i ∧ s = true) ∧ (l = j ∧ t = true) then g else 1 := by
  rw [path,outside_center,one_mul]
  cases t <;> simp [edge,pulse,outer,backwards,single_head]

end
end TargetBareClover

#print axioms TargetBareClover.height
#print axioms TargetBareClover.level
#print axioms TargetBareClover.outside_center
#print axioms TargetBareClover.backwards
#print axioms TargetBareClover.single_head
#print axioms TargetBareClover.pulse_path
