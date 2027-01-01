import ActualOldNativeLocalH1OwnSite432
import ActualOldNativeRawReverseLikelihoodLaw432
import OriginalActualEnergyOccurrence851

/-! Original REQUIRED selected-owner scalar factor. The original
live-energy/mandatory constructor definitions are retained (raw all
six, selected affine/mean only; 200r logs, r likelihood, and original
profile kinds). Frozen normalization uses the literal full 500r
seed owner. Exact source: OriginalActualSelectedEnergyRoster851,
OriginalActualGeneratedMandatorySplit851,
ActualOldReverseLocalOwnerScalarWeight432. No changed physical row,
tag tuple, or normalization. -/
noncomputable section
namespace XuGap.NativeSchwartz
variable {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]
def originalFullFrozenFor851 {L2:Type}
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (c:originalFullSeedComponent851 sites r):Finset L2:=by
  classical
  exact frozen.filter fun l=>∃ s,originalFullSeedOwner851 sites r s=c ∧
    site l∈originalFullSeedHalo851 sites r s
end XuGap.NativeSchwartz

namespace XuGap.ActualSelectedEnergyRoster851
open ActualEnergyOccurrence851 NativeSchwartz
variable {F B C K A H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
def physicalEnergyLive (selected:H→A→Bool)(l:EnergyRow H F B C K A):Bool:=
  match l.2 with
  | .inl _=>true
  | .inr (.inl a)=>selected l.1 a
  | .inr (.inr a)=>selected l.1 a
abbrev LiveEnergy (selected:H→A→Bool):Type:=
  {l:EnergyRow H F B C K A//physicalEnergyLive selected l=true}
noncomputable instance (selected:H→A→Bool):Fintype (LiveEnergy (F:=F) (B:=B) (C:=C) (K:=K) selected):=Fintype.ofFinite _
def liveEnergyKind (selected:H→A→Bool)(l:LiveEnergy (F:=F) (B:=B) (C:=C) (K:=K) selected):OriginalShortMandatoryKind851:=
  match l.val.2 with
  | .inl _=>.residualAction
  | .inr _=>.affineRow
end XuGap.ActualSelectedEnergyRoster851

namespace XuGap.ActualGeneratedMandatorySplit851
open NativeSchwartz ActualSelectedEnergyRoster851 ActualEnergyOccurrence851 ActualSixPhysicalRows851
open scoped BigOperators
variable {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]
variable {J K:Type}[Fintype J][Fintype K]
theorem actualMandatoryQueriesSum (sites:Seed→Finset X)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (kindJ:J→OriginalShortMandatoryKind851)(kindK:K→OriginalShortMandatoryKind851)
    (anchorJ:J→Finset X)(anchorK:K→Finset X):
    originalFullMandatoryQueries851 sites r (Sum.elim kindJ kindK) (Sum.elim anchorJ anchorK) C0=
      (originalFullMandatoryQueries851 sites r kindJ anchorJ C0).disjSum
        (originalFullMandatoryQueries851 sites r kindK anchorK C0):=by
  classical
  ext l
  cases l with
  | inl x=>simp [originalFullMandatoryQueries851,originalFullMandatoryNear851]
  | inr y=>simp [originalFullMandatoryQueries851,originalFullMandatoryNear851]

variable {F B C K0 A H De Tag Pr:Type}[Fintype F][Fintype B][Fintype C][Fintype K0][Fintype A][Fintype H]
 [Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
abbrev PhysicalMandatory (selected:H→A→Bool):Type:=
  (LiveEnergy (F:=F) (B:=B) (C:=C) (K:=K0) selected)⊕(De⊕(Tag⊕Pr))
def physicalMandatoryKind (selected:H→A→Bool)(kindPr:Pr→OriginalShortMandatoryKind851):
    PhysicalMandatory (F:=F) (B:=B) (C:=C) (K0:=K0) (De:=De) (Tag:=Tag) (Pr:=Pr) selected→OriginalShortMandatoryKind851:=
  Sum.elim (liveEnergyKind selected)
    (Sum.elim (fun _=>.pairedWindowLog) (Sum.elim (fun _=>.likelihood) kindPr))
def physicalMandatoryAnchors (selected:H→A→Bool)(anchor:EnergyRow H F B C K0 A→X)
    (anchorsDe:De→Finset X)(anchorsTag:Tag→Finset X)(anchorsPr:Pr→Finset X):
    PhysicalMandatory (F:=F) (B:=B) (C:=C) (K0:=K0) (De:=De) (Tag:=Tag) (Pr:=Pr) selected→Finset X:=
  Sum.elim (fun l=>{anchor l.val}) (Sum.elim anchorsDe (Sum.elim anchorsTag anchorsPr))
def physicalMandatoryValue (D:H→Rows F B C K0)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ):
    PhysicalMandatory (F:=F) (B:=B) (C:=C) (K0:=K0) (De:=De) (Tag:=Tag) (Pr:=Pr) selected→ℂ:=
  Sum.elim (fun l=>Complex.exp (-β*(energyValue D w selected cur mean l.val:ℂ)))
    (Sum.elim (fun d=>Complex.exp (detLog d)) (Sum.elim (fun l=>(likelihood l:ℂ)) profile))
end XuGap.ActualGeneratedMandatorySplit851

namespace XuGap.ActualOldReverseRawTaggedPredictor432
open NativeSchwartz ActualSelectedEnergyRoster851 ActualGeneratedMandatorySplit851 ActualEnergyOccurrence851 ActualSixPhysicalRows851
open scoped BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
/-- Original selected-owner B as the literal generated mandatory
query, including actual selected energy, determinant windows,
likelihood tags, profiles, and separate frozen link factors. -/
def actualOldNativeInstalledOwnerFactor432
    (sites:Seed→Finset Y)(r:ℝ)(o:originalFullSeedComponent851 sites r)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ):ℂ:=
  (∏ l∈originalFullMandatoryQueries851 sites r
      (physicalMandatoryKind (F:=F) (B:=B) (C:=C) (K0:=K) (De:=De) (Tag:=Tag) (Pr:=Pr) selected kindPr)
      (physicalMandatoryAnchors selected (energyAnchor fine noise coarse compl affine) anchorsDe anchorsTag anchorsPr) o,
      physicalMandatoryValue D w selected cur mean β detLog likelihood profile l)*
    (∏ _l∈originalFullFrozenFor851 sites r frozen fsite o,sg⁻¹)

theorem actualOldNativeInstalledOwnerLikelihoodNonzero432
    (sites:Seed→Finset Y)(r:ℝ)(o:originalFullSeedComponent851 sites r)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ)
    (hB:actualOldNativeInstalledOwnerFactor432 sites r o fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile≠0):
    (∏l∈originalFullMandatoryQueries851 sites r (fun _=>.likelihood) anchorsTag o,(likelihood l:ℂ))≠0:=by
  classical
  unfold actualOldNativeInstalledOwnerFactor432 at hB
  unfold physicalMandatoryKind physicalMandatoryAnchors physicalMandatoryValue at hB
  rw [actualMandatoryQueriesSum,actualMandatoryQueriesSum,actualMandatoryQueriesSum] at hB
  simp only [Finset.prod_disjSum,Sum.elim_inl,Sum.elim_inr] at hB
  intro hz
  apply hB
  rw [hz]
  simp
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualGeneratedMandatorySplit851.actualMandatoryQueriesSum
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeInstalledOwnerLikelihoodNonzero432
