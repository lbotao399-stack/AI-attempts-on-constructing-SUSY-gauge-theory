import TargetBareClover.Edge

/-! Rooted faces before any averaging. The two directed paths have the same end. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

def path (U : Links) (i j : Fin 4) (s t : Bool) : SU2 :=
  edge U 1 i s * edge U (1 + displacement i s) j t

def face (U : Links) (i j : Fin 4) (s t : Bool) : SU2 :=
  path U i j s t * (path U j i t s)⁻¹

theorem face_swap (U : Links) (i j : Fin 4) (s t : Bool) :
    face U j i t s = (face U i j s t)⁻¹ := by
  simp [face]

theorem path_pull {M : Mat} {U V : Links} (g : PulledBack M U V)
    {i j k l : Fin 4} {p q : Bool} (h : column M i k p) (r : column M j l q)
    (s t : Bool) : path V i j s t = path U k l (carry p s) (carry q t) := by
  rw [path,edge_pull g h,edge_pull g r,about_displacement h,about_center]
  rfl

theorem face_pull {M : Mat} {U V : Links} (g : PulledBack M U V)
    {i j k l : Fin 4} {p q : Bool} (h : column M i k p) (r : column M j l q)
    (s t : Bool) : face V i j s t = face U k l (carry p s) (carry q t) := by
  rw [face,path_pull g h r,path_pull g r h]
  rfl

end
end TargetBareClover

#print axioms TargetBareClover.path
#print axioms TargetBareClover.face
#print axioms TargetBareClover.face_swap
#print axioms TargetBareClover.path_pull
#print axioms TargetBareClover.face_pull
