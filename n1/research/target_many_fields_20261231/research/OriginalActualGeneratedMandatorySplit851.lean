import OriginalActualSelectedEnergyRoster851
import OriginalActualAncillaryLikelihood851
import Mathlib.Tactic

/-! Literal original mandatory roster of a generated owner: live energy,
paired local window logs, actual frame/bond likelihoods, and genuine
remaining eligible profiles. The full old query rule is preserved,
split by physical constructor before summing; no arbitrary incidence
oracle or absent affine identity as a physical label. -/
namespace XuGap.ActualGeneratedMandatorySplit851
open NativeSchwartz ActualSelectedEnergyRoster851 ActualOwnerEnergyExponential851
 ActualEnergyOccurrence851 ActualSixPhysicalRows851 ActualAncillaryLikelihood851
 ActualCompulsoryScalarProduct851 ActualCompulsoryOwnerFinal851 ActualOwnerEnergyBinding851
open scoped BigOperators
noncomputable section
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

variable {F B C K0 A H De Tag Pr Fr:Type}[Fintype F][Fintype B][Fintype C][Fintype K0][Fintype A][Fintype H]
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

theorem actualGeneratedEnergyQueryProduct (sites:Seed→Finset X)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (anchor:EnergyRow H F B C K0 A→X)(D:H→Rows F B C K0)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ):
    (∏ l∈originalFullMandatoryQueries851 sites r (liveEnergyKind (F:=F) (B:=B) (C:=C) (K:=K0) selected)
      (fun l=>{anchor l.val}) C0,Complex.exp (-β*(energyValue D w selected cur mean l.val:ℂ)))=
    (∏ e∈ownerRows (nativeFullH200Mask sites r C0) anchor,Complex.exp (-β*(energyValue D w selected cur mean e:ℂ))):=by
  classical
  rw [←actualSelectedEnergyProduct (nativeFullH200Mask sites r C0) anchor D w selected cur mean β]
  rw [←actualOriginalSelectedEnergyRoster sites r C0 anchor selected,Finset.prod_map]
  rfl

/-- Equality before the owner bound. All actual mandatory factors are
registered in the prescribed original physical kind/anchor rule; the
separate frozen Haar roster is whatever the actual selected sector
assigned. The fact that a likelihood is zero costs no logarithm. -/
theorem actualGeneratedMandatoryProduct (sites:Seed→Finset X)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (anchor:EnergyRow H F B C K0 A→X)(D:H→Rows F B C K0)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (anchorsDe:De→Finset X)(anchorsTag:Tag→Finset X)(anchorsPr:Pr→Finset X)(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ):
    (∏ l∈originalFullMandatoryQueries851 sites r (physicalMandatoryKind (F:=F) (B:=B) (C:=C) (K0:=K0) (De:=De) (Tag:=Tag) (Pr:=Pr) selected kindPr)
      (physicalMandatoryAnchors selected anchor anchorsDe anchorsTag anchorsPr) C0,
      physicalMandatoryValue D w selected cur mean β detLog likelihood profile l)=
    (∏ e∈ownerRows (nativeFullH200Mask sites r C0) anchor,Complex.exp (-β*(energyValue D w selected cur mean e:ℂ)))*
      ((∏ d∈originalFullMandatoryQueries851 sites r (fun _=>.pairedWindowLog) anchorsDe C0,Complex.exp (detLog d))*
        ((∏ l∈originalFullMandatoryQueries851 sites r (fun _=>.likelihood) anchorsTag C0,(likelihood l:ℂ))*
          (∏ l∈originalFullMandatoryQueries851 sites r kindPr anchorsPr C0,profile l))):=by
  classical
  unfold physicalMandatoryKind physicalMandatoryAnchors physicalMandatoryValue
  rw [actualMandatoryQueriesSum,actualMandatoryQueriesSum,actualMandatoryQueriesSum]
  simp only [Finset.prod_disjSum,Sum.elim_inl,Sum.elim_inr]
  rw [actualGeneratedEnergyQueryProduct]

end
end XuGap.ActualGeneratedMandatorySplit851
#print axioms XuGap.ActualGeneratedMandatorySplit851.actualMandatoryQueriesSum
#print axioms XuGap.ActualGeneratedMandatorySplit851.actualGeneratedEnergyQueryProduct
#print axioms XuGap.ActualGeneratedMandatorySplit851.actualGeneratedMandatoryProduct
