import ActualOldReverseLocalOwnerLivePrerequisites432
import ActualOldReverseHeldTaggedMandatoryMeasurable432
import ActualOldReverseHeldTaggedGeneratedOwnerNumerics432

/-! Direct old literal tagged live-profile prerequisites on same current\nactual Val, original Sf/Sn, and own selected global B owner.\nNo aggregate profile hEq or false energy on zero. -/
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

local notation "Val" => actualOldReverseHeldTaggedMeasurableOwnerValues432 G A0 a b hδ
  steps step row v V cutC cut j0 β Aflat r χ rho δ W cchart Sf Sn covered bad active

variable (Geo:ActualOwnerGeometry
    (Y:=XuGap.ActualGeneratedSeedGeometry851.NativeSite M.val)(Seed:=Seed)
    (F:=F)(B:=B)(C:=C)(K:=K)(A:=InputRow F B)(H:=H)
    (Fr:=Link N.val)(De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)
    (Pr:=ActualOldOwnerProfileKey432 F B N.val))

open ActualGeneratedOwnerModulus851 ActualChosenSeedSector851 ActualNativeCurvatureChord851
  NativeSchwartz
variable (o:originalFullSeedComponent851 Geo.sites Geo.r)(z:A0.used→ℝ)
variable (hlive:actualOldReverseSelectedOwnerFactor432 Geo Val β o z≠0)
variable (hχ1:∀u,0≤u→u≤1→χ u=1)(hχ0:∀u,4≤u→χ u=0)

theorem actualOldReverseHeldTaggedLiveFineProfile432(p:F)
    (ha:0<δ*v.t)
    (hl:(Sum.inl p:ActualOldOwnerProfileKey432 F B N.val)∈
      generatedProfileRows Geo.sites Geo.r o Geo.kindPr Geo.anchorsPr):
    (p∈Sf→δ*v.t≤chord ((X z h0).fineGroup p))∧
    (p∉Sf→chord ((X z h0).fineGroup p)≤2*(δ*v.t)):=by
  classical
  have h:=actualOldReverseSelectedOwnerLiveProfile432 Geo Val o β z hlive
    (.inl p) hl χ (δ*v.t) (chord ((X z h0).fineGroup p)) ha (Real.sqrt_nonneg _)
    hχ1 hχ0 (decide (p∈Sf)) (by simp [actualOldReverseHeldTaggedMeasurableOwnerValues432,
      actualOldReverseHeldWeightedOwnerValues432,actualOldOwnerProfileValue432])
  simpa using h

theorem actualOldReverseHeldTaggedLiveNoiseProfile432(p:B)
    (ha:0<W*v.t)
    (hl:(Sum.inr (Sum.inl p):ActualOldOwnerProfileKey432 F B N.val)∈
      generatedProfileRows Geo.sites Geo.r o Geo.kindPr Geo.anchorsPr):
    (p∈Sn→W*v.t≤chord ((X z h0).noiseGroup p))∧
    (p∉Sn→chord ((X z h0).noiseGroup p)≤2*(W*v.t)):=by
  classical
  have h:=actualOldReverseSelectedOwnerLiveProfile432 Geo Val o β z hlive
    (.inr (.inl p)) hl χ (W*v.t) (chord ((X z h0).noiseGroup p)) ha (Real.sqrt_nonneg _)
    hχ1 hχ0 (decide (p∈Sn)) (by simp [actualOldReverseHeldTaggedMeasurableOwnerValues432,
      actualOldReverseHeldWeightedOwnerValues432,actualOldOwnerProfileValue432])
  simpa using h

theorem actualOldReverseHeldTaggedLiveH1Likelihood432
    (l:ActualOldReverseLikelihoodKey432 M.val)
    (hl:l∈generatedLikelihoodRows Geo.sites Geo.r o Geo.anchorsTag):
    actualOldReverseHeldRawLikelihood432 G A0 a b z l≠0:=
  (actualOldReverseSelectedOwnerLivePrerequisites432 Geo Val o β z hlive).2 l hl

end
end Step17Source.Occupied.Marked
