import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic
namespace Paper
open scoped BigOperators symmDiff
abbrev Axes := Fin 4

/-- Character of a Clifford/curvature subset under the indicated coordinate
sign flips. An even flip preserves orientation. -/
def axisFlipCharacter (I F : Finset Axes) : ℤ := (-1)^(I ∩ F).card

def evenAxisInvariant (I : Finset Axes) : Prop :=
  ∀ F : Finset Axes, Even F.card → axisFlipCharacter I F=1

instance (I : Finset Axes) : Decidable (evenAxisInvariant I) := by
  unfold evenAxisInvariant
  infer_instance

/-- Exact finite hypercubic character classification; checked exhaustively over
the 16 subsets and the even coordinate flips, with kernel decide. -/
theorem evenAxisInvariant_iff (I : Finset Axes) :
    evenAxisInvariant I ↔ I=∅ ∨ I=Finset.univ := by
  have h : ∀ I : Finset Axes, evenAxisInvariant I ↔ I=∅ ∨ I=Finset.univ := by decide
  exact h I

def derivativeAxisCharacter (I : Finset Axes) (μ : Axes) : Prop :=
  evenAxisInvariant (I ∆ {μ})

instance (I : Finset Axes) (μ : Axes) : Decidable (derivativeAxisCharacter I μ) := by
  unfold derivativeAxisCharacter
  infer_instance

/-- One derivative can pair only with the vector or axial Clifford monomial. -/
theorem derivativeAxisCharacter_iff (I : Finset Axes) (μ : Axes) :
    derivativeAxisCharacter I μ ↔ I={μ} ∨ I=Finset.univ.erase μ := by
  have h : ∀ (I : Finset Axes) (μ : Axes),
    derivativeAxisCharacter I μ ↔ I={μ} ∨ I=Finset.univ.erase μ := by decide
  exact h I μ

def curvaturePairCharacter (I J : Finset Axes) : Prop :=
  evenAxisInvariant (I ∆ J)

instance (I J : Finset Axes) : Decidable (curvaturePairCharacter I J) := by
  unfold curvaturePairCharacter
  infer_instance

/-- Two two-form coordinates can pair only identically or complementarily. -/
theorem curvaturePairCharacter_iff (I J : Finset Axes) (hI : I.card=2) (hJ : J.card=2) :
    curvaturePairCharacter I J ↔ I=J ∨ I=Finset.univ\J := by
  have h : ∀ I J : Finset Axes, I.card=2 → J.card=2 →
    (curvaturePairCharacter I J ↔ I=J ∨ I=Finset.univ\J) := by decide
  exact h I J hI hJ

/-- The empty character is scalar and the full four-axis character
is odd under a single actual coordinate reflection. -/
theorem empty_full_reflection_character (μ : Axes) :
    axisFlipCharacter ∅ {μ}=1 ∧ axisFlipCharacter Finset.univ {μ}= -1 := by
  have h : ∀ μ : Axes, axisFlipCharacter ∅ {μ}=1 ∧
    axisFlipCharacter Finset.univ {μ}= -1 := by decide
  exact h μ

#print axioms evenAxisInvariant_iff
#print axioms derivativeAxisCharacter_iff
#print axioms curvaturePairCharacter_iff
#print axioms empty_full_reflection_character
end Paper
