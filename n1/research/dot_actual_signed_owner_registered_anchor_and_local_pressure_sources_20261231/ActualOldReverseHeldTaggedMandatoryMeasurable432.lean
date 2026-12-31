import ActualOldOriginalMandatoryValueMeasurable432
import ActualOldReverseHeldTaggedGeneratedOwnerNumerics432

/-! Actual reverse old mandatory numeric factor Borel
terminal on the literal held chart. All six energies,
weighted affine and actual original profile/Q/H1 use
same Used coordinates. The fixed real/complex determinant
and chart Haar scalar do not acquire extra normalizers. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualGeneratedComponentIntegrated851 ActualGeneratedMandatorySplit851
  ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualOldReverseRawTaggedPredictor432
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{I Seed:Type}[Fintype I][DecidableEq I][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (XuGap.ActualGeneratedSeedGeometry851.NativeSite M.val):=
  XuGap.ActualGeneratedSeedGeometry851.nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "R" => ActualOldAllChannelInputRow432 N M
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (A0:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)
variable (hUnique:∀(y:Site M.val)(U:Config N.val),rawSiteOK432 G U y→∀f:Patch→SU2,
      (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
variable (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (V:Config M.val)(cutC:Paper.Lattice M)(cut:ℕ)
local notation "X" => actualOldReverseHeldTaggedMovingInput432 G A0 a b hδ
    steps step row v V cutC cut
local notation "h0" => actualFirstIdentityChannel432
variable (j0:ℝ)(β:ℂ)(Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (r:ℝ)(χ rho:ℝ→ℝ)(hχ:Measurable χ)(hρ:Measurable rho)
variable (δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
variable (covered:Site N.val→Bool)(bad:(A0.used→ℝ)→Site N.val→Bool)
variable (active:Link N.val→Bool)
variable (hbad:∀x,MeasurableSet {z:A0.used→ℝ|bad z x=true})

def actualOldReverseHeldTaggedMeasurableOwnerValues432:=
  actualOldReverseHeldWeightedOwnerValues432 A0 X j0 β Aflat step.L r
    χ rho δ W cchart Sf Sn covered bad active
    (actualOldReverseHeldPhysicalLinkRadius432 A0) JN
    (fun (_:Unit)=>rawSiteOK432 G) (fun (_:Unit)=>rawSiteEligible432 G)
    (fun (_:Unit)=>rawBondOK432 G) G.decode (fun _=>()) a b

local notation "Val" => actualOldReverseHeldTaggedMeasurableOwnerValues432 G A0 a b hδ
  steps step row v V cutC cut j0 β Aflat r χ rho δ W cchart Sf Sn covered bad active

variable (Geo:ActualOwnerGeometry
    (Y:=XuGap.ActualGeneratedSeedGeometry851.NativeSite M.val)(Seed:=Seed)
    (F:=F)(B:=B)(C:=C)(K:=K)(A:=InputRow F B)(H:=H)
    (Fr:=Link N.val)(De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)
    (Pr:=ActualOldOwnerProfileKey432 F B N.val))

include hUnique hχ hρ hbad in
theorem actualOldReverseHeldTaggedMandatoryMeasurable432
    (l:PhysicalMandatory (F:=F)(B:=B)(C:=C)(K0:=K)(De:=Link N.val)
      (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=ActualOldOwnerProfileKey432 F B N.val)
      Geo.selected):
    Measurable (actualMandatoryValue Geo Val β l):=by
  have he:=fun h=>actualOldReverseHeldTaggedSixEnergyMeasurable432 G A0 a b hδ
    hUnique steps step row v V cutC cut h
  have hf:∀p,Measurable (fun z:A0.used→ℝ=>
      chord ((X z h0).fineGroup p)):=by
    intro p
    exact actualOldRegisteredFineChordMeasurable432 (actualOldDiagonalHistory432 steps)
      step row v _ _ _ _ cut
      ((actualOldSignedNativeFieldContinuous432 N A0.cut h0).measurable.comp
        (actualOldHeldRawNativeMeasurable432 A0)) p
  have hn:∀p,Measurable (fun z:A0.used→ℝ=>
      chord ((X z h0).noiseGroup p)):=by
    intro p
    exact actualOldRegisteredNoiseChordMeasurable432 (actualOldDiagonalHistory432 steps)
      step row v _ _ _ _ cut measurable_const
      ((actualOldSignedNativeFieldContinuous432 M cutC h0).measurable.comp
        (actualOldReverseHeldTaggedRawQMeasurable432 A0 G a b hδ hUnique)) p
  exact actualOldOriginalMandatoryValueMeasurable432 Geo Val
    (fun h=>(he h).1) (fun h=>(he h).2.1) (fun h=>(he h).2.2.1)
    (fun h=>(he h).2.2.2.1) (fun h=>(he h).2.2.2.2.1) (fun h=>(he h).2.2.2.2.2)
    (actualOldReverseHeldWeightedAffineCurrentMeasurable432 A0)
    (fun _ _=>measurable_const) (fun _=>measurable_const)
    (actualOldReverseHeldTaggedRawLikelihoodMeasurable432 A0 G a b hUnique)
    (actualOldOwnerProfileMeasurable432 (fun z=>X z h0) v.t (fun _=>rfl)
      χ rho hχ hρ δ W cchart Sf Sn covered bad active
      (actualOldReverseHeldPhysicalLinkRadius432 A0)
      (actualOldReverseHeldPhysicalLinkRadiusMeasurable432 A0) hf hn hbad) β l

theorem actualOldReverseHeldTaggedFrozenValueMeasurable432(l:Link N.val):
    Measurable (actualFrozenValue Val l):=measurable_const

end
end Step17Source.Occupied.Marked
