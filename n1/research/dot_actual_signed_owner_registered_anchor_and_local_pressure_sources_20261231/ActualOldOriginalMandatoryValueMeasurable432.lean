import ActualOldReverseHeldAffineProfileMeasurable432
import OriginalActualGeneratedComponentIntegrated851

/-! Original literal mandatory factor Borel assembly from
the same actual six energies and already weighted affine
coordinates. The fixed real/complex coefficients are the
original value at this chart. Actual H1 likelihood is
never moved into the outer measure. -/
namespace XuGap
open ActualGeneratedComponentIntegrated851 ActualGeneratedMandatorySplit851
  ActualEnergyOccurrence851 ActualSixPhysicalRows851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Z Y Seed F B C K A H Fr De Tag Pr:Type*}
 [MeasurableSpace Z][PseudoMetricSpace Y][Fintype Y][Fintype Seed]
 [Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
 [Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (hF:∀h p,Measurable (fun z=>fineEnergy (V.rows z h) p))
variable (hB:∀h p,Measurable (fun z=>noiseEnergy (V.rows z h) p))
variable (hC:∀h p,Measurable (fun z=>coarseEnergy (V.rows z h) p))
variable (hM:∀h p,Measurable (fun z=>mismatchEnergy (V.rows z h) p))
variable (hN:∀h p,Measurable (fun z=>complementEnergy (V.rows z h) p))
variable (hD:∀h p,Measurable (fun z=>defectEnergy (V.rows z h) p))
variable (hcur:∀h p,Measurable (fun z=>V.cur z h p))
variable (hmean:∀h p,Measurable (fun z=>V.mean z h p))
variable (hsg:Measurable V.sg)(hdet:∀p,Measurable (fun z=>V.detLog z p))
variable (hl:∀p,Measurable (fun z=>V.likelihood z p))
variable (hpr:∀p,Measurable (fun z=>V.profile z p))

include hF hB hC hM hN hD in
theorem actualOldMandatoryRawValueMeasurable432(h:H)(p:RawRow F B C K):
    Measurable (fun z=>rawValue (V.rows z h) p):=by
  rcases p with p|p|p|p|p|p
  · exact hF h p
  · exact hB h p
  · exact hC h p
  · exact hM h p
  · exact hN h p
  · exact hD h p

include hF hB hC hM hN hD hcur hmean in
theorem actualOldMandatoryEnergyValueMeasurable432(l:EnergyRow H F B C K A):
    Measurable (fun z=>energyValue (V.rows z) G.w G.selected (V.cur z) (V.mean z) l):=by
  classical
  rcases l with ⟨h,p⟩
  rcases p with p|p|p
  · exact measurable_const.mul
      (actualOldMandatoryRawValueMeasurable432 V hF hB hC hM hN hD h p)
  · by_cases hs:G.selected h p=true
    · simpa [energyValue,hs] using ((hcur h p).pow 2).neg.div_const _
    · simp [energyValue,hs]
  · by_cases hs:G.selected h p=true
    · simpa [energyValue,hs] using ((hmean h p).pow 2).div_const _
    · simp [energyValue,hs]

include hF hB hC hM hN hD hcur hmean hdet hl hpr in
theorem actualOldOriginalMandatoryValueMeasurable432(β:ℂ)
    (l:PhysicalMandatory (F:=F)(B:=B)(C:=C)(K0:=K)(De:=De)(Tag:=Tag)(Pr:=Pr) G.selected):
    Measurable (actualMandatoryValue G V β l):=by
  rcases l with e|d|t|p
  · exact Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp
        (actualOldMandatoryEnergyValueMeasurable432 G V hF hB hC hM hN hD hcur hmean e.val)))
  · exact Complex.continuous_exp.measurable.comp (hdet d)
  · exact Complex.measurable_ofReal.comp (hl t)
  · exact hpr p

include hsg in
theorem actualOldOriginalFrozenValueMeasurable432(l:Fr):
    Measurable (actualFrozenValue V l):=hsg.inv

end
end XuGap
