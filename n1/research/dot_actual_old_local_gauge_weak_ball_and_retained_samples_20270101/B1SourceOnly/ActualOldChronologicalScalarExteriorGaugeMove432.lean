import ActualOldFullExteriorGaugeMap432
import ActualChronologicalScalarExtraction432
import ActualOldPhysicalExteriorEmptyCoefficientMove432

/-! Original identity scalar extraction after local grouping and
connected/restore output. The physical output augmentation is
preserved by the full actual exterior colour action. It is not
the empty external marked subset, and no scalar is emitted twice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
variable {Site E Out Field:Type*}
  [DecidableEq Site][LinearOrder E][Fintype E][LinearOrder Out][Fintype Out]
local notation "Ext"=>CoeffExt (Out:=Out)
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=Out)

theorem actualOldExteriorSlotAction_empty432
    (T:(Out→₀ℂ)→ₗ[ℂ](Out→₀ℂ))(v:Ext):
    actualOutputCoefficient ∅ (actualOldExteriorSlotAction432 T v)=actualOutputCoefficient ∅ v:=by
  induction v using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [(actualOldExteriorSlotAction432 T).commutes]
  | ι x =>
    unfold actualOldExteriorSlotAction432
    rw [ExteriorAlgebra.map_apply_ι,actualOldPhysicalExteriorGeneratorEmpty432,
      actualOldPhysicalExteriorGeneratorEmpty432]
  | mul a b ha hb =>
    rw [map_mul]
    change actualOldExteriorEmptyCoeffRing432
      (actualOldExteriorSlotAction432 T a*actualOldExteriorSlotAction432 T b)=
      actualOldExteriorEmptyCoeffRing432 (a*b)
    simp only [map_mul]
    exact congrArg₂ (·*·) ha hb
  | add a b ha hb =>
    simp only [map_add,ha,hb]

variable (T:(Out→₀ℂ)→ₗ[ℂ](Out→₀ℂ))
variable (flags:Field→Finset Site)(X:Finset Site)
variable (identity:Field)(hi:ActualGood (flags identity) X)
variable (f:∀U:Field,ActualGood (flags U) X→Bank)
local notation "Moved"=>fun U h=>actualOldExteriorBankAction432 T (f U h)

theorem actualOldChronologicalScalarExteriorMove432(shortRegular:Bool)(I:Finset E):
    actualChronologicalEmittedScalar flags X identity hi Moved shortRegular I=
      actualChronologicalEmittedScalar flags X identity hi f shortRegular I:=by
  unfold actualChronologicalEmittedScalar actualOwnShortScalar actualOldExteriorBankAction432
  split
  · exact actualOldExteriorSlotAction_empty432 T _
  · rfl

theorem actualOldChronologicalRetainedExteriorMove432
    (shortRegular:Bool)(U:Field)(I:Finset E):
    actualChronologicalShortRegularReturn flags X identity hi Moved shortRegular U I=
      actualOldExteriorSlotAction432 T
        (actualChronologicalShortRegularReturn flags X identity hi f shortRegular U I):=by
  classical
  unfold actualChronologicalShortRegularReturn
  split
  · rw [map_sub,(actualOldExteriorSlotAction432 T).commutes,
      actualOldChronologicalScalarExteriorMove432 T flags X identity hi f]
    rfl
  · simp

theorem actualOldChronologicalForcedExteriorMove432
    (shortRegular:Bool)(U:Field)(I:Finset E):
    actualChronologicalForcedScalarCorrection flags X identity hi Moved shortRegular U I=
      actualChronologicalForcedScalarCorrection flags X identity hi f shortRegular U I:=by
  unfold actualChronologicalForcedScalarCorrection
  rw [actualOldChronologicalScalarExteriorMove432 T flags X identity hi f]

end Step17Source.Occupied.Marked
