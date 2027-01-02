import OriginalActualGeneratedComponentIntegrated851
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedMandatorySplit851 ActualEnergyOccurrence851
  ActualSixPhysicalRows851 MeasureTheory
noncomputable section
set_option quotPrecheck false
variable {Y Seed F B C K A H Fr De Tag Pr Z:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [MeasurableSpace Z]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

/-- Every literal original energy, determinant, likelihood and profile
mandatory factor and frozen Haar inverse is Borel from its own real or
complex value. Selected mask is the same fixed physical geometry. -/
theorem actualOriginalMandatoryFrozenBorel432 (β:ℂ)
    (hRaw:∀h r,Measurable (fun z:Z=>rawValue (V.rows z h) r))
    (hCur:∀h a,Measurable (fun z:Z=>V.cur z h a))
    (hMean:∀h a,Measurable (fun z:Z=>V.mean z h a))
    (hDet:∀d,Measurable (fun z:Z=>V.detLog z d))
    (hLike:∀t,Measurable (fun z:Z=>V.likelihood z t))
    (hProfile:∀p,Measurable (fun z:Z=>V.profile z p))
    (hsg:Measurable V.sg):
    (∀l,Measurable (fun z:Z=>actualMandatoryValue G V β l z))∧
    (∀l:Fr,Measurable (fun z:Z=>actualFrozenValue V l z)):=by
  have hE:∀l:EnergyRow H F B C K A,
      Measurable (fun z:Z=>energyValue (V.rows z) G.w G.selected (V.cur z) (V.mean z) l):=by
    intro l
    rcases l with ⟨h,r⟩
    rcases r with p|a
    · exact measurable_const.mul (hRaw h p)
    · rcases a with a|a
      · by_cases hs:G.selected h a=true
        · simpa [energyValue,hs] using ((hCur h a).pow_const 2).neg.div_const 2
        · simp [energyValue,hs,measurable_const]
      · by_cases hs:G.selected h a=true
        · simpa [energyValue,hs] using ((hMean h a).pow_const 2).div_const 2
        · simp [energyValue,hs,measurable_const]
  refine ⟨?_,fun l=>hsg.inv⟩
  intro l
  rcases l with l|l
  · change Measurable (fun z:Z=>Complex.exp (-β*(energyValue (V.rows z) G.w G.selected (V.cur z) (V.mean z) l.val:ℂ)))
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hE l.val)))
  · rcases l with d|l
    · exact Complex.continuous_exp.measurable.comp (hDet d)
    · rcases l with t|p
      · exact Complex.continuous_ofReal.measurable.comp (hLike t)
      · exact hProfile p
#print axioms actualOriginalMandatoryFrozenBorel432
end
end XuGap.ActualGeneratedComponentIntegrated851
