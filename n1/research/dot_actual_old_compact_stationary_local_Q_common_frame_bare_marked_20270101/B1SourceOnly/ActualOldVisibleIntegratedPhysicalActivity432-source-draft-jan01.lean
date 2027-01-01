import ActualOldVisibleOriginalChronologicalMarkedRead432
import ActualOldLaterProvenanceConditionalPriorBanksCharge432

/-! The completed physical activity bank constructor using original
canonical coordinates. Its true support and marked occurrence list are
supplied by the actual selected physical component. The conditional
coefficient is the literal original same-Used one (including all
selected scalar/provenance factors) and any outer reference measure
is applied only once. This constructor does not replace its source. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
namespace ActualOldVisiblePhysical432

variable {E O Site : Type} [Fintype E] [LinearOrder E]
  [Fintype O] [LinearOrder O] [DecidableEq Site]

/-- Exact coefficientwise assembly, using the same actual canonical
output basis as actualCoefficientIntegral and the connected bank. -/
def actualVisibleConditionalVector432 (v : Finset O → ℂ) : CoeffExt (Out:=O) :=
  ∑ o : Finset O, v o • actualOutputBasis o

theorem actualVisibleConditionalVector_read432 (v : Finset O → ℂ) (o : Finset O) :
    actualOutputCoefficient o (actualVisibleConditionalVector432 v) = v o := by
  classical
  simp [actualVisibleConditionalVector432,actualOutputCoefficient]

theorem actualVisibleConditionalVector_grade432
    (q : E → ZMod 4) (ch : O → ZMod 4) (I : Finset E)
    (v : Finset O → ℂ)
    (h : ∀ o, v o ≠ 0 → (∑ i ∈ o, ch i) = ∑ i ∈ I, q i) :
    actualOldExteriorCharge432 ch (∑ i ∈ I, q i) (actualVisibleConditionalVector432 v) := by
  intro o hn
  exact h o (by simpa [actualVisibleConditionalVector_read432] using hn)

def actualVisibleIntegratedPhysicalActivity432
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (support D : Finset Site) (markedInput : List (Finset E))
    (hNonempty : ∀ I ∈ markedInput, I.Nonempty)
    (hDisjoint : markedInput.Pairwise Disjoint)
    (v : Z → Finset O → ℂ) :
    ActualIntegratedFullActivity (Site:=Site) (ExtLabel:=E) (Out:=O) where
  X := support
  D := D
  markedInput := markedInput
  markedNonempty := hNonempty
  markedDisjoint := hDisjoint
  value := actualCoefficientIntegral μ (fun z => actualVisibleConditionalVector432 (v z))

theorem actualVisibleIntegratedPhysicalActivity_read432
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (support D : Finset Site) (markedInput : List (Finset E))
    (hNonempty : ∀ I ∈ markedInput, I.Nonempty)
    (hDisjoint : markedInput.Pairwise Disjoint)
    (v : Z → Finset O → ℂ) (o : Finset O) :
    actualOutputCoefficient o
      (actualVisibleIntegratedPhysicalActivity432 μ support D markedInput hNonempty hDisjoint v).value =
      ∫ z, v z o ∂μ := by
  rw [actualVisibleIntegratedPhysicalActivity432,actualCoefficientIntegral_read]
  simp [actualVisibleConditionalVector_read432]

theorem actualVisibleIntegratedPhysicalActivity_grade432
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (support D : Finset Site) (markedInput : List (Finset E))
    (hNonempty : ∀ I ∈ markedInput, I.Nonempty)
    (hDisjoint : markedInput.Pairwise Disjoint)
    (v : Z → Finset O → ℂ) (q : E → ZMod 4) (ch : O → ZMod 4)
    (h : ∀ z o, v z o ≠ 0 →
      (∑ i ∈ o, ch i) = ∑ i ∈ markedInput.foldr (· ∪ ·) ∅, q i) :
    let A := actualVisibleIntegratedPhysicalActivity432 μ support D markedInput hNonempty hDisjoint v
    actualOldExteriorCharge432 ch (∑ i ∈ A.labels, q i) A.value := by
  exact actualOldCoefficientIntegralCharge432 μ ch _ _
    (fun z => actualVisibleConditionalVector_grade432 q ch _ (v z) (h z))

end ActualOldVisiblePhysical432
