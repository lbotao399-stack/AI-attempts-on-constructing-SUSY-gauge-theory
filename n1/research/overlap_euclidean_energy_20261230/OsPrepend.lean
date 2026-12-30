import OsSlabClaim
import OsTranslate

/-!
# The ordered insertion in front of a strictly translated word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ} {E : Word R} {t : ℝ≥0}

theorem join_word (b : Stable R) (E F : Word R) : Right R (E.val ++ F.val) := by
  refine ⟨b.product _ _ E.property.1 F.property.1,?_⟩
  intro a k
  exact (List.mem_append.mp k).elim (E.property.2 a) (F.property.2 a)

def prepend (M : Motion R) (b : Stable R) (E : Word R) (t : ℝ≥0) (F : Word R) : Word R :=
  ⟨_,join_word b E (later M t F)⟩

theorem prepend_val (M : Motion R) (b : Stable R) (E : Word R) (t : ℝ≥0) (F : Word R) :
    (prepend M b E t F).val = E.val ++ translate M (time t) F.val := rfl

theorem prepend_empty (M : Motion R) (b : Stable R) (E : Word R) (t : ℝ≥0) :
    prepend M b E t (empty R) = E := Subtype.ext (List.append_nil _)

#print axioms OsReflection.join_word
#print axioms OsReflection.prepend
#print axioms OsReflection.prepend_val
#print axioms OsReflection.prepend_empty
end OsReflection
