import FdTestForms
import IrTranslate
import GoT.Lib.Labels

/-!
# All four compact tests reduce exactly to single words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

variable {I : Type} (F : I → T.U.smooth)

theorem word_star : WordStar T F ↔ WeakStar T (Submodule.span ℂ (Set.range F)) := by
  constructor
  · intro h V f g k p
    exact generating_form F T.U.smooth.subtype (T.U.smooth.subtype ∘ₗ T.field V f)
      (T.U.smooth.subtype ∘ₗ T.field (T.star V) g) T.U.smooth.subtype (h V f g k p)
  · intro h V f g k p i j
    exact h V f g k p _ (generator_mem F i) _ (generator_mem F j)

theorem word_move : WordMove T F ↔ WeakMove T (Submodule.span ℂ (Set.range F)) := by
  constructor
  · intro h V x f g k p
    exact generating_entry F (translation T x * T.field V f) (T.field V g * translation T x)
      (h V x f g k p)
  · intro h V x f g k p i j
    exact h V x f g k p _ (generator_mem F i) _ (generator_mem F j)

theorem word_lorentz : WordLorentz T F ↔ WeakLorentz T (Submodule.span ℂ (Set.range F)) := by
  constructor
  · intro h V A B f g k j p
    exact generating_entry F (lo T A * T.field V f) (T.field (T.rot (A,B) V) g * lo T A)
      (h V A B f g k j p)
  · intro h V A B f g k z p i j
    exact h V A B f g k z p _ (generator_mem F i) _ (generator_mem F j)

theorem word_pair (V Z : T.L) (c : ℂ) :
    WordPair T F V Z c ↔ WeakPair T (Submodule.span ℂ (Set.range F)) V Z c := by
  constructor
  · intro h f g k j p
    have r := generating_entry F (T.field V f * T.field Z g) (c • (T.field Z g * T.field V f))
    simp only [LinearMap.smul_apply,Module.End.mul_apply,Submodule.coe_smul_of_tower,
      inner_smul_right] at r
    exact r (h f g k j p)
  · intro h f g k z p i j
    exact h f g k z p _ (generator_mem F i) _ (generator_mem F j)

theorem word_local : WordLocal T F ↔ WeakLocal T (Submodule.span ℂ (Set.range F)) := by
  simp only [WordLocal,WeakLocal,word_pair F]

theorem word_tests : WordTestsClaim := by
  intro T I F
  exact ⟨word_star F,word_move F,word_lorentz F,word_local F⟩

#print axioms FieldReconstruction.word_star
#print axioms FieldReconstruction.word_move
#print axioms FieldReconstruction.word_lorentz
#print axioms FieldReconstruction.word_pair
#print axioms FieldReconstruction.word_local
#print axioms FieldReconstruction.word_tests
end FieldReconstruction
