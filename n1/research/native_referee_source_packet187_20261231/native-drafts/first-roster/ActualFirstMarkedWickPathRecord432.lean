import ActualFirstRawMarkedRoster432
import ActualGeneratedSelectedFullVector432
import ActualAuthorMarkedPathExterior432

/-! A raw literal physical branch fixes its exact ordered occurrence
bank. Construct the existing native W from the *path data* rather
than an independent W. Real versus fitted complex row coefficients
must come from the actual occupied rectangular answer. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualPhysicalPathProduct851
open scoped BigOperators
variable {M N : ℕ+} {Z : Type}
variable (t : RawMarkedTerm M)

abbrev InputOccurrence := Fin t.slots.length
def inputSlot (i : InputOccurrence t) : Paper.Component M := t.slots.get i

variable {P : Paper.Component N → Paper.Component M → Type*}
  [∀ i j, Fintype (P i j)]
variable {Q : Paper.Component M → Paper.Component M → Type*}
  [∀ i j, Fintype (Q i j)]

abbrev ActualOpenOccurrence (i : InputOccurrence t) :=
  Σ q : Paper.Component N, P q (inputSlot t i)

/-- Literal physical occurrence labels, not deduplicated by slot.
The path bank can contain several distinct paths to the same output.
Odd labels are per occurrence; repeated microscopic slot is handled by
the actual ordered Wick cancellations, not by deleting an index. -/
def firstWickValues
    (a : Z → ∀ r s, P r s → ℂ)
    (c : Z → ∀ r s, Q r s → ℂ)
    (U : Z → Paper.GaugeField (M*2))
    (h : ℝ) (out : Finset (Slot N)) :
    ActualWickValues (Z:=Z) (Out:=Slot N)
      (O:=ActualOpenOccurrence (P:=P) t)
      (PT:=fun i j : InputOccurrence t => Q (inputSlot t i) (inputSlot t j))
      (SK:=InputOccurrence t) where
  key := Function.Embedding.refl _
  openCoeff z i p := a z p.1 (inputSlot t i) p.2
  pairCoeff z i j p := c z (inputSlot t i) (inputSlot t j) p
  target _ p := slotEquiv N p.1
  out := out
  h := h
  scalar z := t.scalar (U z)

theorem actual_open_path_read
    (a : Z → ∀ r s, P r s → ℂ) (c : Z → ∀ r s, Q r s → ℂ)
    (U : Z → Paper.GaugeField (M*2)) (h : ℝ) (out : Finset (Slot N))
    (z : Z) (i : InputOccurrence t) :
    trueOpenKernel ((firstWickValues t a c U h out).openCoeff z)
      (firstWickValues t a c U h out).target i =
      ∑ r : Paper.Component N,
        actualPathMatrix (a z) r (inputSlot t i) •
          XuGap.ActualWickOrderedRecords851.signedBasis (Slot N) (slotEquiv N r) := by
  classical
  simp [firstWickValues,trueOpenKernel,Fintype.sum_sigma,actualPathMatrix,Finset.sum_smul]

theorem actual_pair_path_read
    (a : Z → ∀ r s, P r s → ℂ) (c : Z → ∀ r s, Q r s → ℂ)
    (U : Z → Paper.GaugeField (M*2)) (h : ℝ) (out : Finset (Slot N))
    (z : Z) (i j : InputOccurrence t) :
    truePairKernel (fun i j => (firstWickValues t a c U h out).pairCoeff z i j)
      h i j =
      actualPathMatrix (c z) (inputSlot t i) (inputSlot t j)/(h:ℂ)^2 := by
  classical
  simp [firstWickValues,truePairKernel,actualPathMatrix,Finset.sum_div]

/-- The genuine raw scalar stays inside the selected history until
the actual fine fiber integration; it is not a product of means. -/
theorem actual_firstWick_scalar
    (a : Z → ∀ r s, P r s → ℂ) (c : Z → ∀ r s, Q r s → ℂ)
    (U : Z → Paper.GaugeField (M*2)) (h : ℝ) (out : Finset (Slot N))
    (z : Z) :
    (firstWickValues t a c U h out).scalar z = t.scalar (U z) := rfl

#print axioms actual_open_path_read
#print axioms actual_pair_path_read
#print axioms actual_firstWick_scalar
end Step17Source.Occupied.HardTwo
