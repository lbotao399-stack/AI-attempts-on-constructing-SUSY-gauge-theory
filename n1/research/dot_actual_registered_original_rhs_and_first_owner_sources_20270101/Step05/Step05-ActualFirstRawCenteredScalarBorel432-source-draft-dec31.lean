import ActualFirstRawMarkedRoster432
import ActualThreeListPhysicalWordProducer432
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Actual raw physical marked word, not an arbitrary Borel exterior
source: expand its literal finite RawMarkedTerm roster and apply
the original linear whole phase/contact/reversal once. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualExteriorCoefficientRead851 MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N:ℕ+}

theorem actualFirstRawCenteredTermCoeff432
    (t:RawMarkedTerm N)(U:Paper.GaugeField (N*2))(S:Finset (Slot N)):
    actualOutputCoefficient S (actualWholeRawCentered N (t.eval U))=
      t.scalar U*actualOutputCoefficient S
        (actualWholeRawCentered N ((t.slots.map Paper.gluino).prod)):=by
  simp [RawMarkedTerm.eval,actualWholeRawCentered,actualCenteredAuthor,originalCenteredFirstList,
    map_smul,smul_eq_mul]

theorem actualFirstRawCenteredTermSumCoeff432
    (l:List (RawMarkedTerm N))(U:Paper.GaugeField (N*2))(S:Finset (Slot N)):
    actualOutputCoefficient S (actualWholeRawCentered N (rawTermSum l U))=
      (l.map (fun t=>t.scalar U*actualOutputCoefficient S
        (actualWholeRawCentered N ((t.slots.map Paper.gluino).prod)))).sum:=by
  induction l with
  | nil=>simp [rawTermSum,actualWholeRawCentered,actualCenteredAuthor,originalCenteredFirstList]
  | cons t l ih=>
    have he:rawTermSum (t::l) U=t.eval U+rawTermSum l U:=rfl
    rw [he]
    simp only [actualWholeRawCentered,actualCenteredAuthor,originalCenteredFirstList,map_add]
    change actualOutputCoefficient S (actualWholeRawCentered N (t.eval U))+
      actualOutputCoefficient S (actualWholeRawCentered N (rawTermSum l U))=_
    rw [actualFirstRawCenteredTermCoeff432,ih]
    rfl

theorem actualFirstRawCenteredTermSumBorel432
    (l:List (RawMarkedTerm N))(U:Z→Paper.GaugeField (N*2))(S:Finset (Slot N))
    (hm:∀t∈l,Measurable (fun z=>t.scalar (U z))):
    Measurable (fun z=>actualOutputCoefficient S (actualWholeRawCentered N (rawTermSum l (U z)))):=by
  simp_rw [actualFirstRawCenteredTermSumCoeff432]
  induction l with
  | nil=>exact measurable_const
  | cons t l ih=>
    simp only [List.map_cons,List.sum_cons]
    exact ((hm t (by simp)).mul measurable_const).add (ih (fun a ha=>hm a (by simp [ha])))

theorem actualFirstRawPhysicalCenteredBorel432
    (l:List (RawPhysicalMark N))(U:Z→Paper.GaugeField (N*2))(S:Finset (Slot N))
    (hm:∀t∈wordTerms l,Measurable (fun z=>t.scalar (U z))):
    Measurable (fun z=>actualOutputCoefficient S (actualWholeRawCentered N (rawPhysicalWord N l (U z)))):=by
  simpa only [wordTerms_eval] using actualFirstRawCenteredTermSumBorel432 (wordTerms l) U S hm
end
end Step17Source.Occupied.Marked
