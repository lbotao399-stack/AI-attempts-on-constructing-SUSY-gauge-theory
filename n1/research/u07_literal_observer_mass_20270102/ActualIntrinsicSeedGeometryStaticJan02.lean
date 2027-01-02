import ActualIntrinsicLocalMaskReplayJan02
import ActualIntrinsicOwnerChartJan02
import ActualCorrectedPaddedStencilJan02

/-! Literal raw physical potential seed site geometry on
every held Config. The actual old registered copied Input
has fixed geometric fx/axes/bond fields independent of
numerical U,V,Qcopy. Hence the same unlabeled raw seed
universe serves all canonical local completions. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open XuGap.ActualChosenSeedSector851
noncomputable section
variable {N M:ℕ+}{Read J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "P"=>S.template
local notation "C"=>P.common
local notation "Raw"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)
variable (V Qcopy V' Qcopy':Config M.val)
local notation "X" V Q=>actualExplicitCopiedInputQJan02 P V v cut Q actualFirstIdentityChannel432

def actualIntrinsicPotentialPhysicalSeedSitesJan02(s:Raw):Finset (NativeSite M.val):=
  Sum.elim (physicalFineIncident (X V Qcopy) C.gaugeStep.L)
    (Sum.elim (physicalNoiseIncident (X V Qcopy)) (fun f=>{f})) s

/-- Same exact original geometric fields at different held
output links and their actual copied predictor.
No numerical field equality assumed outside the true reads. -/
theorem actualIntrinsicPotentialPhysicalSeedSitesEqJan02(s:Raw):
    actualIntrinsicPotentialPhysicalSeedSitesJan02 S v cut V Qcopy s=
    actualIntrinsicPotentialPhysicalSeedSitesJan02 S v cut V' Qcopy' s:=by
  rcases s with p|b|f <;> rfl

variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (Bad:Finset (NativeSite M.val))
theorem actualIntrinsicGeneratedSeedSitesEqJan02(s:actualChosenSeeds Sf Sn Bad):
    generatedSeedSites (X V Qcopy) C.gaugeStep.L id Sf Sn Bad s=
      actualIntrinsicPotentialPhysicalSeedSitesJan02 S v cut V Qcopy s.val:=rfl

end
end Step17Source.Occupied.Marked
