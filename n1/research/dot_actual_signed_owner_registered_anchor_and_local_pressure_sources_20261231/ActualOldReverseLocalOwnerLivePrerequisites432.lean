import ActualOldReverseLocalOwnerScalarMeasurable432
import ActualOldOwnerProfileFactors432

/-! Original live selected old B prerequisites. Same true
global owner query and frozen product; if nonzero every
literal required profile/likelihood is nonzero. H205
physical test radius enters actual H300/304 query list
using genuine incident anchors. Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
  ActualCompulsoryScalarProduct851 NativeSchwartz
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr ι:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype ι][DecidableEq ι]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (o:originalFullSeedComponent851 G.sites G.r)

theorem actualOldReverseSelectedOwnerLivePrerequisites432
    (β:ℂ)(z:ι→ℝ)(hlive:actualOldReverseSelectedOwnerFactor432 G V β o z≠0):
    (∀l∈generatedProfileRows G.sites G.r o G.kindPr G.anchorsPr,V.profile z l≠0)∧
    (∀l∈generatedLikelihoodRows G.sites G.r o G.anchorsTag,V.likelihood z l≠0):=by
  classical
  change actualGeneratedOwnerProduct G.sites G.r o G.fine G.noise G.coarse G.compl G.affine
    (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
    G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z)≠0 at hlive
  rw [actualGeneratedOwnerProductExact] at hlive
  have hAnc:=(mul_ne_zero.mp hlive).1
  have hPr:=(mul_ne_zero.mp (mul_ne_zero.mp hAnc).1).2
  have hTag:=(mul_ne_zero.mp hAnc).2
  constructor
  · intro l hl
    exact Finset.prod_ne_zero_iff.mp hPr l hl
  · intro l hl hz
    exact (Finset.prod_ne_zero_iff.mp hTag l hl) (by simp [hz])

theorem actualOldReverseSelectedOwnerPrerequisiteHalo432(l:Pr)
    (s:Seed)(x y:Y)(hr:0≤G.r)(hs:originalFullSeedOwner851 G.sites G.r s=o)
    (hx:x∈G.anchorsPr l)(hy:y∈G.sites s)(hNear:dist x y≤205*G.r)
    (hKind:205≤(G.kindPr l).radius):
    l∈generatedProfileRows G.sites G.r o G.kindPr G.anchorsPr:=by
  unfold generatedProfileRows
  exact (originalFullMandatoryQueryMem851 G.sites G.r G.kindPr G.anchorsPr o l).mpr
    ⟨s,hs,x,hx,y,hy,hNear.trans (mul_le_mul_of_nonneg_right hKind hr)⟩

open ActualChosenSeedSector851 in
theorem actualOldReverseSelectedOwnerLiveProfile432
    (β:ℂ)(z:ι→ℝ)(hlive:actualOldReverseSelectedOwnerFactor432 G V β o z≠0)
    (l:Pr)(hl:l∈generatedProfileRows G.sites G.r o G.kindPr G.anchorsPr)
    (χ:ℝ→ℝ)(a r:ℝ)(ha:0<a)(hr:0≤r)
    (hχ1:∀x,0≤x→x≤1→χ x=1)(hχ0:∀x,4≤x→χ x=0)(isSeed:Bool)
    (hEq:V.profile z l=(if isSeed then (largeProfile χ a r:ℂ) else (smallProfile χ a r:ℂ))):
    (isSeed=true→a≤r) ∧ (isSeed=false→r≤2*a):=by
  have hn:V.profile z l≠0:=(actualOldReverseSelectedOwnerLivePrerequisites432 G V o β z hlive).1 l hl
  constructor
  · intro h
    have hL:largeProfile χ a r≠0:=fun hz=>hn (by simp [hEq,h,hz])
    exact actualLargeProfileLower χ a r ha hr hχ1 hL
  · intro h
    have hS:smallProfile χ a r≠0:=fun hz=>hn (by simp [hEq,h,hz])
    exact actualSmallProfileUpper χ a r ha hχ0 hS

end
end XuGap.ActualGeneratedComponentIntegrated851
