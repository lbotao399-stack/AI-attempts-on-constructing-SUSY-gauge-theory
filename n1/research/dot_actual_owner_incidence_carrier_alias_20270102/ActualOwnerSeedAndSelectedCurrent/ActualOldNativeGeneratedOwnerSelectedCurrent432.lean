import OriginalActualGeneratedOwnerData851

/-! Rebind the original owner numerical certificate to the literal current
by equality on selected annular rows. Unselected current entries cannot
enter the negative affine term; no false Taylor estimate on them is
needed. All raw and ancillary prices remain exactly the same. -/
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

theorem actualNegativeAffineSelectedCong432 (own:Y→Bool)(affine:A→Y)(selected:A→Bool)
    (cur cur':A→ℝ)(h:∀ p,own (affine p)=true→selected p=true→cur p=cur' p):
    negativeAffine own affine selected cur=negativeAffine own affine selected cur':=by
  classical
  unfold negativeAffine
  apply Finset.sum_congr rfl
  intro p _
  cases ho:own (affine p) <;> cases hs:selected p <;> simp [ho,hs,h]

def actualGeneratedOwnerNumericsSelectedRebind432
    {sites:Seed→Finset Y}{r:ℝ}{C0:originalFullSeedComponent851 sites r}
    {fine:H→F→Y}{noise:H→B→Y}{coarse:H→C→Y}{compl:H→K→Y}{affine:H→A→Y}
    {D:H→Rows F B C K}{w:H→ℝ}{selected:H→A→Bool}{cur cur' mean:H→A→ℝ}{β:ℂ}
    {frozen:Finset Fr}{fsite:Fr→Y}{sg:ℂ}
    {anchorsDe:De→Finset Y}{anchorsTag:Tag→Finset Y}{anchorsPr:Pr→Finset Y}{kindPr:Pr→OriginalShortMandatoryKind851}
    {detLog:De→ℂ}{likelihood:Tag→ℝ}{profile:Pr→ℂ}{c t:ℝ}
    (g:GeneratedOwnerNumerics sites r C0 fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile c t)
    (h:∀ k p,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (affine k p)=true→
      selected k p=true→cur k p=cur' k p):
    GeneratedOwnerNumerics sites r C0 fine noise coarse compl affine D w selected cur' mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile c t:=by
  classical
  refine ⟨g.E,g.L,g.G,g.P,g.H0,g.Bf,g.Bd,g.Bt,
    g.hInner,?_,g.hReserve,g.hG,g.hP,g.hH,g.hsg,g.hdet,g.hfactor,
    g.hl0,g.hl,g.hF,g.hD,g.hT,g.hAbsorb⟩
  have hh:∀ k,negativeAffine (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
       (affine k) (selected k) (cur k)=negativeAffine (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
       (affine k) (selected k) (cur' k):=fun k=>actualNegativeAffineSelectedCong432 _ _ _ _ _ (h k)
  simpa only [←hh] using g.hAnn

end
end XuGap.ActualGeneratedOwnerData851
#print axioms XuGap.ActualGeneratedOwnerData851.actualNegativeAffineSelectedCong432
#print axioms XuGap.ActualGeneratedOwnerData851.actualGeneratedOwnerNumericsSelectedRebind432
