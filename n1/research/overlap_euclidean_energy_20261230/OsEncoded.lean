import OsMotionClaim

/-!
# A representation exists on every realization of the final form
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

def ActionClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} {h : List L → ℂ} (M : Motion R), Regular M h →
    ∀ S, Realizes (kernel R h) S → Acts M S

#print axioms OsReflection.ActionClaim
end OsReflection
