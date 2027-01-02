import ActualOldReverseLocalOwnerScalarWeight432
import ActualOldOriginalMandatoryFrozenBorel432
import ActualOldOriginalSixRowsFieldsBorel432
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Direct same-law weighted sharp R0 factor measurability
receiver. The new strict original mandatory/frozen Borel
source is used on the existing selected owner values. There
is no new geometry, law, or score coefficient. The actual
ratio/base/score Borel and row field sources remain required.
Native coimport replay pending. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
  ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851
  ActualGeneratedMandatorySplit851 ActualEnergyOccurrence851
  ActualSixPhysicalRows851 MeasureTheory
open Step17Source.Occupied.HardTwo
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed]
 [Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
 [Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ][Fintype ι][DecidableEq ι]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _

theorem actualOldReverseSelectedOwnerFactorBorelJan02(β:ℂ)
    (hM:∀l,Measurable (fun z:ι→ℝ=>actualMandatoryValue G V β l z))
    (hF:∀l:Fr,Measurable (fun z:ι→ℝ=>actualFrozenValue V l z))
    (owner:originalFullSeedComponent851 G.sites G.r):
    Measurable (actualOldReverseSelectedOwnerFactor432 G V β owner):=by
  unfold actualOldReverseSelectedOwnerFactor432
  exact (Finset.measurable_fun_prod _ (fun l _=>hM l)).mul
    (Finset.measurable_fun_prod _ (fun l _=>hF l))

theorem actualOldReverseLocalOwnerScalarWeightBorelJan02
    (O:Finset (originalFullSeedComponent851 G.sites G.r))(β:ℂ)
    (ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ)
    (hRaw:∀h r,Measurable (fun z:ι→ℝ=>rawValue (V.rows z h) r))
    (hCur:∀h a,Measurable (fun z:ι→ℝ=>V.cur z h a))
    (hMean:∀h a,Measurable (fun z:ι→ℝ=>V.mean z h a))
    (hDet:∀d,Measurable (fun z:ι→ℝ=>V.detLog z d))
    (hLike:∀t,Measurable (fun z:ι→ℝ=>V.likelihood z t))
    (hProfile:∀p,Measurable (fun z:ι→ℝ=>V.profile z p))
    (hsg:Measurable V.sg)
    (hRatio:∀g,Measurable (ratio g))(hBase:Measurable base)(hScore:Measurable score):
    Measurable (actualOldReverseLocalOwnerScalarWeight432 G V O β ratio base score):=by
  obtain ⟨hM,hF⟩:=actualOriginalMandatoryFrozenBorel432 G V β
    hRaw hCur hMean hDet hLike hProfile hsg
  have hOwn:Measurable (fun z:ι→ℝ=>
      ∏owner∈O,actualOldReverseSelectedOwnerFactor432 G V β owner z):=
    Finset.measurable_fun_prod _ (fun owner _=>
      actualOldReverseSelectedOwnerFactorBorelJan02 G V β hM hF owner)
  have hRat:Measurable (fun z:ι→ℝ=>∏g,ratio g z):=
    Finset.measurable_fun_prod _ (fun g _=>hRatio g)
  unfold actualOldReverseLocalOwnerScalarWeight432
  exact ((hOwn.mul hRat).mul hBase).mul hScore

/-- Same factor receipt from literal six-row field Borel
data, not a free measurable raw-energy callback. -/
theorem actualOldReverseLocalOwnerScalarWeightBorelFromRowsJan02
    (O:Finset (originalFullSeedComponent851 G.sites G.r))(β:ℂ)
    (ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ)
    (hRows:∀h,ActualRowsFieldsBorel432 (fun z:ι→ℝ=>V.rows z h))
    (hCur:∀h a,Measurable (fun z:ι→ℝ=>V.cur z h a))
    (hMean:∀h a,Measurable (fun z:ι→ℝ=>V.mean z h a))
    (hDet:∀d,Measurable (fun z:ι→ℝ=>V.detLog z d))
    (hLike:∀t,Measurable (fun z:ι→ℝ=>V.likelihood z t))
    (hProfile:∀p,Measurable (fun z:ι→ℝ=>V.profile z p))
    (hsg:Measurable V.sg)
    (hRatio:∀g,Measurable (ratio g))(hBase:Measurable base)(hScore:Measurable score):
    Measurable (actualOldReverseLocalOwnerScalarWeight432 G V O β ratio base score):=
  actualOldReverseLocalOwnerScalarWeightBorelJan02 G V O β ratio base score
    (fun h r=>actualRowsRawValueBorel432 _ (hRows h) r)
    hCur hMean hDet hLike hProfile hsg hRatio hBase hScore

end
end XuGap.ActualGeneratedComponentIntegrated851
