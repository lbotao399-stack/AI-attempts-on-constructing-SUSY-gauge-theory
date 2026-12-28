import XuGap.EuclideanTotal
import XuGap.ExteriorStates

/-!
# One-point tests from discrete Euclidean spectators

The prescribed tests include the ordered reflected pairs with an
empty interval at each side of the central insertion. Totality and
point separation are conclusions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable {I : Type} {C : MultipletChart Z F}

structure EuclideanSpectators (C : MultipletChart Z F) (I : Type) where
  eval : I → V →ₗ[ℂ] ℂ
  pair : List (EuclideanLetter ι) → List (EuclideanLetter ι) → I
  read : ∀ l r, eval (pair l r) =
    C.formAt (J.buffered (Z.euclideanWord l)) (J.buffered (Z.euclideanWord r))

variable (E : EuclideanSpectators C I)

def EuclideanSpectators.exterior : ExteriorStates C I where
  eval := E.eval
  states := range Z.euclideanWord
  total := Z.euclidean_total
  buffered := by
    rintro _ ⟨l,rfl⟩ _ ⟨r,rfl⟩
    exact Submodule.subset_span ⟨E.pair l r,E.read l r⟩

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}

theorem EuclideanSpectators.detect (P : PointParity R) (k : C.realTests)
    (kt : C.allTests) {v w : V} (he : ∀ i, E.eval i v = E.eval i w) :
    v = w :=
  (E.exterior.separated P k kt).detects he

#print axioms XuGap.EuclideanSpectators.detect

end XuGap
