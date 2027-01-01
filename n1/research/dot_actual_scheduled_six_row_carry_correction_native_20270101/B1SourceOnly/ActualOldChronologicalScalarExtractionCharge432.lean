import ActualOldOuterCompletedMarkedCharge432
import ActualChronologicalScalarExtraction432

/-! The actual identity-output scalar, eligible emission, retained
regular return and forced correction all preserve the total
external charge. The original flag witness and scalar ledger
are unchanged; identity-field coefficient only, not empty
external subset. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {Site E Out Field:Type*}
 [DecidableEq Site][LinearOrder E][Fintype E][LinearOrder Out][Fintype Out]
variable (flags:Field→Finset Site)(X:Finset Site)
variable (identity:Field)(hi:ActualGood (flags identity) X)
variable (f:∀U:Field,ActualGood (flags U) X→ExternalBank (ExtLabel:=E)(Out:=Out))
variable (q:E→ZMod 4)(ch:Out→ZMod 4)
variable (hf:∀U h,actualOldMarkedBankGrade432 q ch (f U h))

theorem actualOldOwnShortScalarCharge432 (I:Finset E)
    (hn:actualOwnShortScalar flags X identity hi f I≠0):
    ∑i∈I,q i=0:=by
  have he:=hf identity hi I ∅ hn
  simpa using he.symm

theorem actualOldChronologicalEmittedCharge432 (short:Bool)(I:Finset E)
    (hn:actualChronologicalEmittedScalar flags X identity hi f short I≠0):
    ∑i∈I,q i=0:=by
  cases short
  · simp [actualChronologicalEmittedScalar] at hn
  · exact actualOldOwnShortScalarCharge432 flags X identity hi f q ch hf I
      (by simpa [actualChronologicalEmittedScalar] using hn)

theorem actualOldChronologicalScalarMapGrade432 (I:Finset E)(a:ℂ)
    (h: a≠0→∑i∈I,q i=0):
    actualOldExteriorCharge432 ch (∑i∈I,q i)
      (algebraMap ℂ (CoeffExt (Out:=Out)) a):=by
  by_cases he:a=0
  · simp only [he,map_zero]
    exact actualOldExteriorChargeZero432 ch _
  · rw [h he,Algebra.algebraMap_eq_smul_one]
    exact actualOldExteriorChargeSmul432 ch 0 a _ (actualOldExteriorChargeOne432 ch)

theorem actualOldChronologicalMaskedGrade432(U:Field):
    actualOldMarkedBankGrade432 q ch (actualChronologicalMaskedBank flags X f U):=by
  intro I
  unfold actualChronologicalMaskedBank
  split
  · exact hf U _ I
  · exact actualOldExteriorChargeZero432 ch _

theorem actualOldChronologicalShortRegularGrade432(short:Bool)(U:Field):
    actualOldMarkedBankGrade432 q ch (actualChronologicalShortRegularReturn flags X identity hi f short U):=by
  intro I
  unfold actualChronologicalShortRegularReturn
  split
  · rename_i hu
    have he:=actualOldChronologicalScalarMapGrade432 q ch I
      (actualChronologicalEmittedScalar flags X identity hi f short I)
      (actualOldChronologicalEmittedCharge432 flags X identity hi f q ch hf short I)
    intro out hn
    by_contra hbad
    apply hn
    rw [map_sub]
    have h1:actualOutputCoefficient out (f U hu I)=0:=by
      by_contra h;exact hbad (hf U hu I out h)
    have h2:actualOutputCoefficient out (algebraMap ℂ (CoeffExt (Out:=Out))
      (actualChronologicalEmittedScalar flags X identity hi f short I))=0:=by
      by_contra h;exact hbad (he out h)
    simp [h1,h2]
  · exact actualOldExteriorChargeZero432 ch _

theorem actualOldChronologicalForcedGrade432(short:Bool)(U:Field):
    actualOldMarkedBankGrade432 q ch
      (actualChronologicalForcedScalarCorrection flags X identity hi f short U):=by
  intro I
  unfold actualChronologicalForcedScalarCorrection
  apply actualOldChronologicalScalarMapGrade432 q ch I
  intro hn
  apply actualOldChronologicalEmittedCharge432 flags X identity hi f q ch hf short I
  intro hz
  exact hn (by simp [hz,actualScalarCorrection])

end
end Step17Source.Occupied.Marked
