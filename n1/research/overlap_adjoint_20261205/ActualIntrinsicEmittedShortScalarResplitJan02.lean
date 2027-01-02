import ActualIntrinsicEmittedBadSupportJan02
import ActualChronologicalScalarExtraction432

/-! Enlarging the output support AFTER the old connected log is exact
for the raw coefficient but not automatically for its scalar-subtracted
return: on G_X \ G_Y the raw bank is zero while the old returned
regular coefficient is -c. The later forced scalar correction therefore
uses the enlarged guard. This is a new exact split of the SAME original
signed exponent. The scalar ledger remains one original identity value;
the old connected/Ursell/restored graphs are unchanged. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFlaggedCorrectionOwner851 XuGap.ActualExteriorCoefficientRead851
noncomputable section
variable {Site E Out Field:Type*}
 [DecidableEq Site][LinearOrder E][Fintype E][LinearOrder Out][Fintype Out]
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=Out)
variable (flags:Field→Finset Site)(X Y:Finset Site)(hXY:X⊆Y)
variable (identity:Field)(hiY:ActualGood (flags identity) Y)
variable (raw:Field→Bank)
variable (hzero:∀U,¬ActualGood (flags U) Y→raw U=(fun _=>0))

theorem actualEmittedGoodOldJan02(U:Field)(hu:ActualGood (flags U) Y):
    ActualGood (flags U) X:=by
  unfold ActualGood at *
  exact Disjoint.mono_right hXY hu

local notation "hiX"=>actualEmittedGoodOldJan02 flags X Y hXY identity hiY

/-- The same actual full numbered regular bank is read on each
proof-bearing good chart. No evaluation at a new fitted identity. -/
def actualEmittedRegularChartJan02(Z:Finset Site):
    ∀U:Field,ActualGood (flags U) Z→Bank:=fun U _=>raw U

local notation "fX"=>actualEmittedRegularChartJan02 flags raw X
local notation "fY"=>actualEmittedRegularChartJan02 flags raw Y

theorem actualEmittedScalarLedgerUnchangedJan02(short:Bool)(I:Finset E):
    actualChronologicalEmittedScalar flags X identity hiX fX short I=
      actualChronologicalEmittedScalar flags Y identity hiY fY short I:=rfl

/-- The two output masks are exactly equivalent on the actual raw
bank. The nontrivial middle domain G_X \ G_Y is paid by its genuine
local zero theorem, not by a bound on a nonexistent value. -/
theorem actualEmittedMaskedBankUnchangedJan02(U:Field)(I:Finset E):
    actualChronologicalMaskedBank flags X fX U I=
      actualChronologicalMaskedBank flags Y fY U I:=by
  classical
  by_cases hy:ActualGood (flags U) Y
  · have hx:=actualEmittedGoodOldJan02 flags X Y hXY U hy
    simp [actualChronologicalMaskedBank,hx,hy,actualEmittedRegularChartJan02]
  · by_cases hx:ActualGood (flags U) X
    · simp [actualChronologicalMaskedBank,hx,hy,actualEmittedRegularChartJan02,hzero U hy]
    · simp [actualChronologicalMaskedBank,hx,hy]

/-- The original exact scalar-extraction equality on both domains
gives equality of RETURN PLUS FORCED CORRECTION. They cannot be
changed separately: on the extra failure domain new return is zero
and new forced correction is -c, with old return -c and old forced
correction zero. -/
theorem actualEmittedScalarReturnResplitJan02(short:Bool)(U:Field)(I:Finset E):
    actualChronologicalShortRegularReturn flags X identity hiX fX short U I+
      actualChronologicalForcedScalarCorrection flags X identity hiX fX short U I=
    actualChronologicalShortRegularReturn flags Y identity hiY fY short U I+
      actualChronologicalForcedScalarCorrection flags Y identity hiY fY short U I:=by
  have hx:=actualChronologicalScalarExtraction_exact flags X identity hiX fX short U I
  have hy:=actualChronologicalScalarExtraction_exact flags Y identity hiY fY short U I
  rw [actualEmittedMaskedBankUnchangedJan02 flags X Y hXY raw hzero U I,
    actualEmittedScalarLedgerUnchangedJan02 flags X Y hXY identity hiY raw short I] at hx
  have he:=hx.symm.trans hy
  apply add_left_cancel (a:=algebraMap ℂ _
    (actualChronologicalEmittedScalar flags Y identity hiY fY short I))
  simpa only [add_assoc] using he

/-- New forced term uses precisely the true new output failure test.
Its later flagged packing must include the actual incident original
flags. This is NOT a change to the preceding regular log or its
omitted correction graph. -/
theorem actualEmittedNewForcedScalarJoinsJan02(short:Bool)(U:Field)(I:Finset E)
    {K:Type*}(oldPacking:K→Finset Site)
    (hcover:∀x∈flags U,∃k,x∈oldPacking k)
    (hn:actualChronologicalForcedScalarCorrection flags Y identity hiY fY short U I≠0):
    ∃k,¬Disjoint (oldPacking k) Y:=
  actualChronologicalScalarCorrection_joins flags Y identity hiY fY short U I oldPacking hcover hn

end
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.Marked
open XuGap.ActualFlaggedCorrectionOwner851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{Site Label Mark Out:Type*}
 [DecidableEq Site][Fintype Label][DecidableEq Label]
 [Fintype Mark][LinearOrder Mark][Fintype Out][LinearOrder Out]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Ext"=>CoeffExt (Out:=Out)
local notation "Field"=>Config N.val
variable (S:Label→ActualIntrinsicEmittedLeafJan02 (N:=N)(Site:=Site)(Mark:=Mark))
variable (v:Field→Label→Ext)(test:Label→Finset Site)(flags:Field→Finset Site)
local notation "Γ"=>actualIntrinsicPhysicalActivityJan02 S v
variable (identity:Field)(odd:Mark→Bool){H:ℕ}
variable (a:ActualFullRegularTuple (Γ identity) H)
variable (hzero:∀U l,flags U∩actualEmittedLeafSupportJan02 (Γ U) test l≠(Γ U l).D→v U l=0)
local notation "X"=>actualFullRegularRootedSupport (Γ identity) a
local notation "Y"=>actualEmittedRegularSupportJan02 (Γ identity) test a
local notation "raw"=>fun U=>actualFullRegularTupleBank (Γ U) odd a

theorem actualIntrinsicRegularEmittedRawMaskZeroJan02(U:Field)
    (h:¬ActualGood (flags U) Y):
    raw U=(fun _=>0):=by
  apply actualEmittedRegularMaskZeroJan02 (Γ U) test (flags U) _ odd a
  · intro l hl
    exact hzero U l hl
  · intro he
    apply h
    simpa [ActualGood,Finset.disjoint_iff_inter_eq_empty] using he

/-- Direct original numbered regular tuple, with its fixed old
Ursell and ordered exterior bank, re-split only after integration.
The new regular return and its new true forced scalar sum to the
same old original returned bank plus old forced scalar. -/
theorem actualIntrinsicRegularScalarResplitJan02
    (hiY:ActualGood (flags identity) Y)(short:Bool)(U:Field)(I:Finset Mark):
    let hXY:=actualEmittedRegularSupportOldSubsetJan02 (Γ identity) test a
    let hiX:=actualEmittedGoodOldJan02 flags X Y hXY identity hiY
    let fX:=actualEmittedRegularChartJan02 flags raw X
    let fY:=actualEmittedRegularChartJan02 flags raw Y
    actualChronologicalShortRegularReturn flags X identity hiX fX short U I+
      actualChronologicalForcedScalarCorrection flags X identity hiX fX short U I=
    actualChronologicalShortRegularReturn flags Y identity hiY fY short U I+
      actualChronologicalForcedScalarCorrection flags Y identity hiY fY short U I:=by
  dsimp only
  exact actualEmittedScalarReturnResplitJan02 flags X Y
    (actualEmittedRegularSupportOldSubsetJan02 (Γ identity) test a)
    identity hiY raw (actualIntrinsicRegularEmittedRawMaskZeroJan02 S v test flags identity odd a hzero)
    short U I

end
end Step17Source.Occupied.Marked
