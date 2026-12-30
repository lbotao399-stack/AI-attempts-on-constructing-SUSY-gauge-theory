import AmProject
import AmPaired

/-!
# Adjoint pairing on the full invariant subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

def Paired (T : Theory) (b d : T.H) : Prop :=
  Fixed T b ∧ Fixed T d ∧
  ∀ A ∈ localPoly T, ∀ D ∈ localPoly T, IsAdj A D →
    ⟪d,(A T.Ω : T.H)⟫_ℂ = ⟪(D T.Ω : T.H),b⟫_ℂ

theorem subtract {b d u v : T.H} (p : Paired T b d) (q : Paired T u v) :
    Paired T (b-u) (d-v) := by
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · rw [map_sub,p.1,q.1]
  · rw [map_sub,p.2.1,q.2.1]
  · intro A a D r e
    rw [inner_sub_left,inner_sub_right,p.2.2 A a D r e,q.2.2 A a D r e]

#print axioms MixedVacuum.Paired
#print axioms MixedVacuum.subtract
end MixedVacuum
