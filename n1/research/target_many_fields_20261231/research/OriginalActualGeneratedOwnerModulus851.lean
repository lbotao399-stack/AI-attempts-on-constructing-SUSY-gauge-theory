import OriginalActualGeneratedMandatorySplit851
import OriginalActualInnerUnionReserve851
import OriginalActualSeedOwnerCardinality851
import Mathlib.Tactic

/-! Original (11.5) compulsory product on its actual generated owner
query roster, with live selected-only energy rows and a paid
likelihood roster. No supplied hTo/hFrom/hValue reindex, independent
owner size, aggregate hSc or aggregate hEnergy. The actual native
inner/annular physical reserve and numerical ancillary price remain
the genuine primary per-sector suppliers. -/
namespace XuGap.ActualGeneratedOwnerModulus851
open NativeSchwartz ActualGeneratedMandatorySplit851 ActualSelectedEnergyRoster851
 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851
 ActualOwnerEnergyExponential851 ActualCompulsoryOwnerFinal851
 ActualCompulsoryScalarProduct851 ActualAncillaryLikelihood851
noncomputable section
open scoped BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]

def generatedDetRows (sites:Seed→Finset Y)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (anchors:De→Finset Y):Finset De:=
  originalFullMandatoryQueries851 sites r (fun _=>.pairedWindowLog) anchors C0

def generatedLikelihoodRows (sites:Seed→Finset Y)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (anchors:Tag→Finset Y):Finset Tag:=
  originalFullMandatoryQueries851 sites r (fun _=>.likelihood) anchors C0

def generatedProfileRows (sites:Seed→Finset Y)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (kind:Pr→OriginalShortMandatoryKind851)(anchors:Pr→Finset Y):Finset Pr:=
  originalFullMandatoryQueries851 sites r kind anchors C0

def generatedFrozenRows (sites:Seed→Finset Y)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (frozen:Finset Fr)(fsite:Fr→Y):Finset Fr:=
  originalFullFrozenFor851 sites r frozen fsite C0

def actualGeneratedOwnerProduct (sites:Seed→Finset Y)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ):ℂ:=
  (∏ l∈originalFullMandatoryQueries851 sites r
      (physicalMandatoryKind (F:=F) (B:=B) (C:=C) (K0:=K) (De:=De) (Tag:=Tag) (Pr:=Pr) selected kindPr)
      (physicalMandatoryAnchors selected (energyAnchor fine noise coarse compl affine) anchorsDe anchorsTag anchorsPr) C0,
      physicalMandatoryValue D w selected cur mean β detLog likelihood profile l)*
    (∏ _l∈generatedFrozenRows sites r C0 frozen fsite,sg⁻¹)

theorem actualGeneratedOwnerProductExact (sites:Seed→Finset Y)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ):
    actualGeneratedOwnerProduct sites r C0 fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile =
    (compulsorySc (generatedFrozenRows sites r C0 frozen fsite) (generatedDetRows sites r C0 anchorsDe)
      (generatedProfileRows sites r C0 kindPr anchorsPr) sg detLog profile *
      (∏ l∈generatedLikelihoodRows sites r C0 anchorsTag,(likelihood l:ℂ)))*
      (∏ l∈ownerRows (nativeFullH200Mask sites r C0) (energyAnchor fine noise coarse compl affine),
        Complex.exp (-β*(energyValue D w selected cur mean l:ℂ))):=by
  classical
  unfold actualGeneratedOwnerProduct
  rw [actualGeneratedMandatoryProduct]
  unfold compulsorySc generatedDetRows generatedLikelihoodRows generatedProfileRows
  ring

theorem actualGeneratedPhysicalOwnerBound (sites:Seed→Finset Y)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ)
    (c t E L G P H0 Bf Bd Bt:ℝ)(hr:0≤r)(hβ:0≤β.re)
    (hw:∀h,0≤w h)(hsum:∑h,w h=1)
    (hNoInner:∀h p,actualInnerUnionMask sites r C0 (affine h p)=true→selected h p=false)
    (hInner:∀h,E≤rawOwnedEnergy (actualInnerUnionMask sites r C0) (fine h) (noise h) (coarse h) (compl h) (D h))
    (hAnn:(-L)≤∑h,(w h*rawOwnedEnergy (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
      (fine h) (noise h) (coarse h) (compl h) (D h)+
      negativeAffine (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0)) (affine h) (selected h) (cur h)))
    (hReserve:c*t^2*(nativeOwnerCount sites r C0:ℝ)≤E-L)
    (hG:0≤G)(hP:0≤P)(hH:0≤H0)(hsg:‖sg⁻¹‖≤Real.exp G)
    (hdet:∀d∈generatedDetRows sites r C0 anchorsDe,(detLog d).re≤P)
    (hfactor:∀l∈generatedProfileRows sites r C0 kindPr anchorsPr,‖profile l‖≤1)
    (hl0:∀l∈generatedLikelihoodRows sites r C0 anchorsTag,0≤likelihood l)
    (hl:∀l∈generatedLikelihoodRows sites r C0 anchorsTag,likelihood l≤Real.exp H0)
    (hF:((generatedFrozenRows sites r C0 frozen fsite).card:ℝ)≤Bf*(nativeOwnerCount sites r C0:ℝ))
    (hD:((generatedDetRows sites r C0 anchorsDe).card:ℝ)≤Bd*(nativeOwnerCount sites r C0:ℝ))
    (hT:((generatedLikelihoodRows sites r C0 anchorsTag).card:ℝ)≤Bt*(nativeOwnerCount sites r C0:ℝ))
    (hAbsorb:G*Bf+P*Bd+H0*Bt≤β.re*c*t^2/2):
    ‖actualGeneratedOwnerProduct sites r C0 fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile‖≤
      Real.exp (-β.re*c*t^2*(nativeOwnerCount sites r C0:ℝ)/2):=by
  rw [actualGeneratedOwnerProductExact]
  have hEn:=compulsoryEnergyFromPhysical (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0)
    fine noise coarse compl affine D w selected cur mean
    (fun x hx=>actualInnerInsideH200 sites r hr C0 x hx) hw hsum hNoInner E L hInner hAnn
  have hs:=actualAncillaryWithLikelihood (generatedFrozenRows sites r C0 frozen fsite)
    (generatedDetRows sites r C0 anchorsDe) (generatedProfileRows sites r C0 kindPr anchorsPr)
    (generatedLikelihoodRows sites r C0 anchorsTag) sg detLog profile likelihood G P H0 Bf Bd Bt
    (nativeOwnerCount sites r C0) hG hP hH hsg hdet hfactor hl0 hl hF hD hT
  exact actualCompulsoryOwnerModulus (nativeFullH200Mask sites r C0) (energyAnchor fine noise coarse compl affine)
    D w selected cur mean β _ c t (G*Bf+P*Bd+H0*Bt) (nativeOwnerCount sites r C0) hβ hs
      (hReserve.trans hEn) hAbsorb

end
end XuGap.ActualGeneratedOwnerModulus851
#print axioms XuGap.ActualGeneratedOwnerModulus851.actualGeneratedOwnerProductExact
#print axioms XuGap.ActualGeneratedOwnerModulus851.actualGeneratedPhysicalOwnerBound
