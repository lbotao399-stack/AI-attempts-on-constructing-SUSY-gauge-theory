import TargetBareClover.Coordinate

/-! All four loops are polynomials in the allowed forward entries, including inverse links. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

theorem edged (y : Point) (i : Fin 4) (s : Bool) :
    coordinates (fun U => edge U y i s) := by
  intro a b
  cases s
  · exact inv_entry_mem (y - Pi.single i 1,i) a b
  · exact entry_mem (y,i) a b

theorem reversed (y : Point) (i : Fin 4) (s : Bool) :
    coordinates (fun U => (edge U y i s)⁻¹) := by
  intro a b
  cases s
  · simp only [edge,Bool.false_eq_true,if_false,inv_inv]
    exact entry_mem (y - Pi.single i 1,i) a b
  · exact inv_entry_mem (y,i) a b

theorem coordinates_face (i j : Fin 4) (s t : Bool) :
    coordinates (fun U => face U i j s t) := by
  simp only [face,path,mul_inv_rev]
  exact product (product (edged _ _ _) (edged _ _ _))
    (product (reversed _ _ _) (reversed _ _ _))

def faceScalar (i j : Fin 4) (s t : Bool) (a : Fin 3) : Bare :=
  ⟨fun U => algebraMap ℂ Gluinos (signal a (face U i j s t)),
    observes (coordinates_face i j s t) a⟩

theorem faceScalar_apply (i j : Fin 4) (s t : Bool) (a : Fin 3) (U : Links) :
    (faceScalar i j s t a).val U =
      algebraMap ℂ Gluinos (signal a (face U i j s t)) := rfl

end
end TargetBareClover

#print axioms TargetBareClover.edged
#print axioms TargetBareClover.reversed
#print axioms TargetBareClover.coordinates_face
#print axioms TargetBareClover.faceScalar
#print axioms TargetBareClover.faceScalar_apply
