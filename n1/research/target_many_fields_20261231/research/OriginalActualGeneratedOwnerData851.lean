import OriginalActualGeneratedOwnerModulus851
import Mathlib.Tactic

/-! Original (11.5) compulsory product on its actual generated owner
query roster, with live selected-only energy rows and a paid
likelihood roster. No supplied hTo/hFrom/hValue reindex, independent
owner size, aggregate hSc or aggregate hEnergy. The actual native
inner/annular physical reserve and numerical ancillary price remain
the genuine primary per-sector suppliers. -/
namespace XuGap.ActualGeneratedOwnerData851
open ActualGeneratedOwnerModulus851 NativeSchwartz ActualGeneratedMandatorySplit851 ActualSelectedEnergyRoster851
 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851
 ActualOwnerEnergyExponential851 ActualCompulsoryOwnerFinal851
 ActualCompulsoryScalarProduct851 ActualAncillaryLikelihood851
noncomputable section
open scoped BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]

/-! Actual generated physical per-owner numerical certificate. This
contains no arbitrary query reindex or supplied complete owner norm.
It records only the actual native raw/annular bounds and fixed physical
scalar prices of that one generated original owner. -/
structure GeneratedOwnerNumerics
    (sites:Seed→Finset Y)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ)(c t:ℝ) where
  E : ℝ
  L : ℝ
  G : ℝ
  P : ℝ
  H0 : ℝ
  Bf : ℝ
  Bd : ℝ
  Bt : ℝ
  hInner : ∀h,E≤rawOwnedEnergy (actualInnerUnionMask sites r C0) (fine h) (noise h) (coarse h) (compl h) (D h)
  hAnn : (-L)≤∑h,(w h*rawOwnedEnergy (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
      (fine h) (noise h) (coarse h) (compl h) (D h)+
      negativeAffine (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0)) (affine h) (selected h) (cur h))
  hReserve : c*t^2*(nativeOwnerCount sites r C0:ℝ)≤E-L
  hG : 0≤G
  hP : 0≤P
  hH : 0≤H0
  hsg : ‖sg⁻¹‖≤Real.exp G
  hdet : ∀d∈generatedDetRows sites r C0 anchorsDe,(detLog d).re≤P
  hfactor : ∀l∈generatedProfileRows sites r C0 kindPr anchorsPr,‖profile l‖≤1
  hl0 : ∀l∈generatedLikelihoodRows sites r C0 anchorsTag,0≤likelihood l
  hl : ∀l∈generatedLikelihoodRows sites r C0 anchorsTag,likelihood l≤Real.exp H0
  hF : ((generatedFrozenRows sites r C0 frozen fsite).card:ℝ)≤Bf*(nativeOwnerCount sites r C0:ℝ)
  hD : ((generatedDetRows sites r C0 anchorsDe).card:ℝ)≤Bd*(nativeOwnerCount sites r C0:ℝ)
  hT : ((generatedLikelihoodRows sites r C0 anchorsTag).card:ℝ)≤Bt*(nativeOwnerCount sites r C0:ℝ)
  hAbsorb : G*Bf+P*Bd+H0*Bt≤β.re*c*t^2/2

theorem GeneratedOwnerNumerics.bound
    {sites:Seed→Finset Y}{r:ℝ}{C0:originalFullSeedComponent851 sites r}
    {fine:H→F→Y}{noise:H→B→Y}{coarse:H→C→Y}{compl:H→K→Y}{affine:H→A→Y}
    {D:H→Rows F B C K}{w:H→ℝ}{selected:H→A→Bool}{cur mean:H→A→ℝ}{β:ℂ}
    {frozen:Finset Fr}{fsite:Fr→Y}{sg:ℂ}
    {anchorsDe:De→Finset Y}{anchorsTag:Tag→Finset Y}{anchorsPr:Pr→Finset Y}{kindPr:Pr→OriginalShortMandatoryKind851}
    {detLog:De→ℂ}{likelihood:Tag→ℝ}{profile:Pr→ℂ}{c t:ℝ}
    (g:GeneratedOwnerNumerics sites r C0 fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile c t)
    (hr:0≤r)(hβ:0≤β.re)(hw:∀ h,0≤w h)(hsum:∑ h,w h=1)
    (hNoInner:∀h p,actualInnerUnionMask sites r C0 (affine h p)=true→selected h p=false):
    ‖actualGeneratedOwnerProduct sites r C0 fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile‖≤
      Real.exp (-β.re*c*t^2*(nativeOwnerCount sites r C0:ℝ)/2):=
  actualGeneratedPhysicalOwnerBound sites r C0 fine noise coarse compl affine D w selected cur mean β
    frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile
    c t g.E g.L g.G g.P g.H0 g.Bf g.Bd g.Bt hr hβ hw hsum hNoInner g.hInner g.hAnn g.hReserve
    g.hG g.hP g.hH g.hsg g.hdet g.hfactor g.hl0 g.hl g.hF g.hD g.hT g.hAbsorb

end
end XuGap.ActualGeneratedOwnerData851
#print axioms XuGap.ActualGeneratedOwnerData851.GeneratedOwnerNumerics.bound
