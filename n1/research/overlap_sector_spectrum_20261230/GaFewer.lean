import GaStable

/-!
# The old fields already test the entire weak commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {P : Module.End ℂ T.L}
    {B z : T.H →L[ℂ] T.H}

theorem narrow_corner (p : Retraction T M P) (k : Corner T z) :
    Corner (selected T P) z :=
  ⟨k.1,k.2.1,fun A a D e => k.2.2 A (selected_poly p a) D (selected_poly p e)⟩

theorem restore_corner (p : Retraction T M P) (s : Seed T) (g : Graded T)
    (b : Seed (selected T P)) (k : Corner (selected T P) z) : Corner T z := by
  refine (maximal s g z).mpr ⟨⟨k.1,k.2.1⟩,fun y m => ?_⟩
  exact ((maximal b (selected_graded p g) z).mp k).2 _ (narrow_corner p m)

theorem test_of_single (s : Seed T) (m : Submodule ℂ T.L) (k : Single T B) : Tests T m B := by
  intro V _ f g a b v _ w _
  obtain ⟨u,y,e⟩ := strong s k v
  rw [e _ (field_poly T V f a),s.field_star _ _ _ b,y]

theorem fewer : FewerClaim := by
  intro T M s g a h B
  refine ⟨?_,test_of_single s M⟩
  intro k
  obtain ⟨P,p⟩ := retraction a
  have b := selected_seed p s a h
  have l := selected_test p a k
  obtain ⟨z,y,u,_⟩ := (characterize b _ (canonical T) B).mp l
  have m := restore_corner p s g b y
  obtain ⟨C,⟨q,_⟩,_⟩ := isometry s z m
  have t := selected_test p a (test_of_single s M q.1)
  have r : Lifts (selected T P) z B := by
    refine ⟨l,fun v hv => ?_⟩
    have e := u v
    rw [VacuumCorner.self (T := T) hv] at e
    exact e.symm
  have w : Lifts (selected T P) z C := ⟨t,q.2⟩
  rw [lift_unique b r w]
  exact q.1

#print axioms SectorSymmetry.narrow_corner
#print axioms SectorSymmetry.restore_corner
#print axioms SectorSymmetry.test_of_single
#print axioms SectorSymmetry.fewer
end SectorSymmetry
