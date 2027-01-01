import TargetReconstruction.Bare.Turned

/-! Signed fine links based at a specified site. The backwards step uses a different link. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

def displacement (i : Fin 4) (s : Bool) : Point :=
  if s then Pi.single i 1 else -(Pi.single i 1)

def edge (U : Links) (y : Point) (i : Fin 4) (s : Bool) : SU2 :=
  if s then U (y,i) else (U (y - Pi.single i 1,i))⁻¹

def carry (p s : Bool) : Bool := if p then s else !s

def column (M : Mat) (i k : Fin 4) (p : Bool) : Prop :=
  M.col i = displacement k p

theorem select {M : Mat} (h : Columns M) (i : Fin 4) :
    ∃ k p, column M i k p := by
  obtain ⟨k,hk,h0⟩ := h i
  rcases hk with hk | hk
  · refine ⟨k,true,?_⟩
    unfold column
    funext l
    by_cases e : l = k
    · subst l
      simp [displacement,Matrix.col,hk]
    · simp [displacement,Matrix.col,h0 l e,Pi.single_eq_of_ne e]
  · refine ⟨k,false,?_⟩
    unfold column
    funext l
    by_cases e : l = k
    · subst l
      simp [displacement,Matrix.col,hk]
    · simp [displacement,Matrix.col,h0 l e,Pi.single_eq_of_ne e]

theorem about_back (M : Mat) (y : Point) (i : Fin 4) :
    aboutOne M (y - Pi.single i 1) = aboutOne M y - M.col i := by
  rw [eq_sub_iff_add_eq,← about_step,sub_add_cancel]

theorem about_displacement {M : Mat} {i k : Fin 4} {p : Bool}
    (h : column M i k p) (y : Point) (s : Bool) :
    aboutOne M (y + displacement i s) =
      aboutOne M y + displacement k (carry p s) := by
  unfold column at h
  cases s
  · rw [show displacement i false = -Pi.single i (1 : ℤ) from rfl,
      ← sub_eq_add_neg,about_back,h]
    cases p <;> simp [displacement,carry,sub_eq_add_neg]
  · rw [show displacement i true = Pi.single i (1 : ℤ) from rfl,about_step,h]
    cases p <;> rfl

theorem about_center (M : Mat) : aboutOne M 1 = 1 := by
  funext k
  simp [aboutOne, Matrix.mulVec, dotProduct]

theorem edge_pull {M : Mat} {U V : Links} (g : PulledBack M U V)
    {i k : Fin 4} {p : Bool} (h : column M i k p) (y : Point) (s : Bool) :
    edge V y i s = edge U (aboutOne M y) k (carry p s) := by
  unfold column at h
  have hk := congrFun h k
  cases p
  · have e : M k i = -1 := by simpa [displacement, Matrix.col] using hk
    cases s
    · simp [edge,carry,(g _ i k).2 e]
    · simp [edge,carry,(g _ i k).2 e,about_step,h,displacement,sub_eq_add_neg]
  · have e : M k i = 1 := by simpa [displacement, Matrix.col] using hk
    cases s <;> simp [edge,carry,(g _ i k).1 e,about_back,h,displacement]

end
end TargetBareClover

#print axioms TargetBareClover.displacement
#print axioms TargetBareClover.edge
#print axioms TargetBareClover.carry
#print axioms TargetBareClover.column
#print axioms TargetBareClover.select
#print axioms TargetBareClover.about_back
#print axioms TargetBareClover.about_displacement
#print axioms TargetBareClover.about_center
#print axioms TargetBareClover.edge_pull
