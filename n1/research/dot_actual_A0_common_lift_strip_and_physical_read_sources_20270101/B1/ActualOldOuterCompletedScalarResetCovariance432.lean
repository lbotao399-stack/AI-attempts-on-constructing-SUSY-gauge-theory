import ActualOldOuterCompletedOrderedBankCovariance432

/-! Actual original identity-output scalar reset AFTER complete
outer-integrated connected bank. Empty physical coefficient
transforms by σ, external subset remains exactly the same.
The forced correction is isolated via original extraction
identity and still requires genuine owner remerge. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualFlaggedCorrectionOwner851
noncomputable section
variable {M:ℕ+}{E Site Field:Type}[Fintype E][LinearOrder E][DecidableEq Site]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Ext"=>ExteriorAlgebra ℂ (SignedSlot (Slot M.val)→₀ℂ)
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=SignedSlot (Slot M.val))
variable (σ:ℂ→+*ℂ)(Φ:Ext→+*Ext)
variable (hc:∀c:ℂ,∀F:Ext,Φ(c•F)=σ c•Φ F)
variable (hEmpty:∀F:Ext,actualOutputCoefficient ∅ (Φ F)=σ(actualOutputCoefficient ∅ F))
variable (flags flags':Field→Finset Site)(X X':Finset Site)
variable (identity:Field)(hi:ActualGood (flags identity) X)(hi':ActualGood (flags' identity) X')
variable (f:∀U:Field,ActualGood (flags U) X→Bank)
variable (f':∀U:Field,ActualGood (flags' U) X'→Bank)
variable (hGood:∀U,ActualGood (flags U) X↔ActualGood (flags' U) X')
variable (hRead:∀U hu hu' I,f' U hu' I=Φ(f U hu I))

theorem actualOldOuterCompletedOwnScalarMove432(I:Finset E):
    actualOwnShortScalar flags' X' identity hi' f' I=
      σ(actualOwnShortScalar flags X identity hi f I):=by
  unfold actualOwnShortScalar
  rw [hRead identity hi hi',hEmpty]

theorem actualOldOuterCompletedEmittedScalarMove432(short:Bool)(I:Finset E):
    actualChronologicalEmittedScalar flags' X' identity hi' f' short I=
      σ(actualChronologicalEmittedScalar flags X identity hi f short I):=by
  cases short
  · simp [actualChronologicalEmittedScalar]
  · simp [actualChronologicalEmittedScalar,actualOldOuterCompletedOwnScalarMove432 σ Φ hEmpty
      flags flags' X X' identity hi hi' f f' hRead]

theorem actualOldOuterCompletedScalarAlgebraMove432(c:ℂ):
    Φ(algebraMap ℂ Ext c)=algebraMap ℂ Ext (σ c):=by
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,hc,map_one]

theorem actualOldOuterCompletedMaskedBankMove432(U:Field)(I:Finset E):
    actualChronologicalMaskedBank flags' X' f' U I=
      Φ(actualChronologicalMaskedBank flags X f U I):=by
  classical
  by_cases hu:ActualGood (flags U) X
  · have hu':ActualGood (flags' U) X':=(hGood U).mp hu
    simp [actualChronologicalMaskedBank,hu,hu',hRead U hu hu']
  · have hu':¬ActualGood (flags' U) X':=fun hh=>hu ((hGood U).mpr hh)
    simp [actualChronologicalMaskedBank,hu,hu']

theorem actualOldOuterCompletedRetainedScalarMove432(short:Bool)(U:Field)(I:Finset E):
    actualChronologicalShortRegularReturn flags' X' identity hi' f' short U I=
      Φ(actualChronologicalShortRegularReturn flags X identity hi f short U I):=by
  classical
  have he:=actualOldOuterCompletedEmittedScalarMove432 σ Φ hEmpty flags flags' X X'
    identity hi hi' f f' hRead short I
  by_cases hu:ActualGood (flags U) X
  · have hu':ActualGood (flags' U) X':=(hGood U).mp hu
    simp [actualChronologicalShortRegularReturn,hu,hu',hRead U hu hu',he,
      actualOldOuterCompletedScalarAlgebraMove432 σ Φ hc]
  · have hu':¬ActualGood (flags' U) X':=fun hh=>hu ((hGood U).mpr hh)
    simp [actualChronologicalShortRegularReturn,hu,hu']

theorem actualOldOuterCompletedForcedScalarMove432(short:Bool)(U:Field)(I:Finset E):
    actualChronologicalForcedScalarCorrection flags' X' identity hi' f' short U I=
      Φ(actualChronologicalForcedScalarCorrection flags X identity hi f short U I):=by
  have h0:=actualChronologicalScalarExtraction_exact flags X identity hi f short U I
  have h1:=actualChronologicalScalarExtraction_exact flags' X' identity hi' f' short U I
  have h0':=congrArg Φ h0
  simp only [map_add] at h0'
  rw [←actualOldOuterCompletedMaskedBankMove432 Φ flags flags' X X' f f' hGood hRead,
    ←actualOldOuterCompletedRetainedScalarMove432 σ Φ hc hEmpty flags flags' X X'
      identity hi hi' f f' hGood hRead short U I,
    actualOldOuterCompletedScalarAlgebraMove432 σ Φ hc,
    ←actualOldOuterCompletedEmittedScalarMove432 σ Φ hEmpty flags flags' X X'
      identity hi hi' f f' hRead short I] at h0'
  exact add_left_cancel (h1.symm.trans h0')

end
end Step17Source.Occupied.Marked
