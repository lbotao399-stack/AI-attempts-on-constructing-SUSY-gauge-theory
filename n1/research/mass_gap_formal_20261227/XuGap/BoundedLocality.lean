import XuGap.GraphObservables

/-!
# Equivalence with spacelike commutation in the bounded field net
-/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap Set
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : FieldGraph H)

variable {ι : Type*} {R : UnitResolution H} (F : ContinuumFields R ι)

def BoundedLocality : Prop :=
  ∀ O V : Set Momentum, apart O V →
    ∀ X ∈ F.observations O, Commute X F.grade.sign →
    ∀ Y ∈ F.observations V, Commute X Y

theorem bounded_iff_operator : BoundedLocality F ↔ OperatorLocality F := by
  constructor
  · intro h O V hv X hx
    obtain ⟨a,b⟩ := even_iff_observed.mp hx
    exact graphComm_of_observed (h O V hv X a (ContinuousLinearMap.ext b))
  · intro h O V hv X hx he Y hy
    have e : EvenAt F O X := even_iff_observed.mpr ⟨hx,fun x =>
      congrArg (fun A : H →L[ℂ] H => A x) he.eq⟩
    exact h.commute hv e hy

#print axioms XuGap.bounded_iff_operator

end XuGap
