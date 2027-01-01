import ActualChronologicalConnectedFullBank432
import OriginalActualFlaggedScalarReset851

/-! Literal original occupied positive-log extraction on a SHORT
regular generated output coefficient. Constant is its own exact
identity-field value, not a freely chosen scalar. Bank retains
external labels and separate real output Wick coordinates. A
forced correction has actual flag witness and must join the old
exceptional support. Numerical scalar ledger is emitted ONCE and
not fed into next G. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFlaggedCorrectionOwner851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable {Site E Out Field:Type*}
 [DecidableEq Site][LinearOrder E][Fintype E][LinearOrder Out][Fintype Out]
variable (flags:Field→Finset Site)(X:Finset Site)
variable (identity:Field)(hi:ActualGood (flags identity) X)
variable (f:∀U:Field,ActualGood (flags U) X→ExternalBank (ExtLabel:=E)(Out:=Out))

/-- This is the actual generated connected coefficient at identity,
read in the empty PHYSICAL output slot, with its external labels
unchanged (not the empty external subset). -/
def actualOwnShortScalar (I:Finset E):ℂ:=
  actualOutputCoefficient ∅ (f identity hi I)

/-- A short unforced scalar is extracted only on the original
record's explicit eligibility. Other output coordinates, and scalar
terms that are not eligible, remain in their existing coefficient. -/
def actualChronologicalEmittedScalar (shortRegular:Bool)(I:Finset E):ℂ:=
  if shortRegular then actualOwnShortScalar flags X identity hi f I else 0

def actualChronologicalMaskedBank (U:Field)(I:Finset E):CoeffExt (Out:=Out):=by
  classical
  exact if hu:ActualGood (flags U) X then f U hu I else 0

def actualChronologicalShortRegularReturn (shortRegular:Bool)(U:Field)(I:Finset E):
    CoeffExt (Out:=Out):=by
  classical
  exact if hu:ActualGood (flags U) X then
    f U hu I-algebraMap ℂ _ (actualChronologicalEmittedScalar flags X identity hi f shortRegular I)
    else 0

def actualChronologicalForcedScalarCorrection (shortRegular:Bool)(U:Field)(I:Finset E):
    CoeffExt (Out:=Out):=by
  classical
  exact algebraMap ℂ _ (actualScalarCorrection (flags U) X
    (actualChronologicalEmittedScalar flags X identity hi f shortRegular I))

/-- Exact same effective positive exponent coefficient, now with
one numerical scalar emission, one retained regular array, and
its genuine forced correction. No evaluation of f in bad chart. -/
theorem actualChronologicalScalarExtraction_exact
    (shortRegular:Bool)(U:Field)(I:Finset E):
    actualChronologicalMaskedBank flags X f U I=
      algebraMap ℂ _ (actualChronologicalEmittedScalar flags X identity hi f shortRegular I)+
      actualChronologicalShortRegularReturn flags X identity hi f shortRegular U I+
      actualChronologicalForcedScalarCorrection flags X identity hi f shortRegular U I:=by
  classical
  by_cases hu:ActualGood (flags U) X
  · simp [actualChronologicalMaskedBank,actualChronologicalShortRegularReturn,
      actualChronologicalForcedScalarCorrection,actualScalarCorrection,hu]
    abel
  · simp [actualChronologicalMaskedBank,actualChronologicalShortRegularReturn,
      actualChronologicalForcedScalarCorrection,actualScalarCorrection,hu]

theorem actualChronologicalScalarCorrection_flag
    (shortRegular:Bool)(U:Field)(I:Finset E)
    (hn:actualChronologicalForcedScalarCorrection flags X identity hi f shortRegular U I≠0):
    ∃x∈flags U,x∈X:=by
  have hsc:actualScalarCorrection (flags U) X
      (actualChronologicalEmittedScalar flags X identity hi f shortRegular I)≠0:=by
    intro he
    apply hn
    simp [actualChronologicalForcedScalarCorrection,he]
  exact actualScalarCorrectionFlag _ _ _ hsc

theorem actualChronologicalScalarCorrection_joins
    (shortRegular:Bool)(U:Field)(I:Finset E)
    {K:Type*}(oldPacking:K→Finset Site)
    (hcover:∀x∈flags U,∃k,x∈oldPacking k)
    (hn:actualChronologicalForcedScalarCorrection flags X identity hi f shortRegular U I≠0):
    ∃k,¬Disjoint (oldPacking k) X:=
  actualFlagCorrectionMeetsOld oldPacking (flags U) X hcover
    (actualChronologicalScalarCorrection_flag flags X identity hi f shortRegular U I hn)

/-- For eligible short regular record the retained identity scalar
coefficient is zero, as required by the next marked Local norm. -/
theorem actualChronologicalShortRegular_zeroIdentity (I:Finset E):
    actualOutputCoefficient ∅
      (actualChronologicalShortRegularReturn flags X identity hi f true identity I)=0:=by
  classical
  unfold actualChronologicalShortRegularReturn
  rw [if_pos hi,map_sub]
  simp [actualChronologicalEmittedScalar,actualOwnShortScalar,actualOutputCoefficient]
  -- scalar map is the actual empty exterior basis, not a slot word
  rw [show actualOutputBasis (O:=Out) ∅=(1:CoeffExt (Out:=Out)) by
      simpa [XuGap.ActualWickOrderedRecords851.openProduct] using
        actualSortedOpenBasis (O:=Out) [] (by simp)]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Source-eligible counts remain counts of actual MARKED INPUT
occurrences; this selector is independent of exterior output degree
and external label cardinal. -/
def actualChronologicalLinearEligible (occurrences:ℕ):Prop:=occurrences=1
def actualChronologicalNonlinearEligible (occurrences:ℕ):Prop:=2≤occurrences

theorem actualChronologicalOccurrencePartition (n:ℕ)(h:0<n):
    actualChronologicalLinearEligible n∨actualChronologicalNonlinearEligible n:=by
  unfold actualChronologicalLinearEligible actualChronologicalNonlinearEligible
  omega

end Step17Source.Occupied.Marked
