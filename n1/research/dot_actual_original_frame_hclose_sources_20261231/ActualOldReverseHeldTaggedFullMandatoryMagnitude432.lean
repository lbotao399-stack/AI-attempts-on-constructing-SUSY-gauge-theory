import ActualOldReverseHeldTaggedMagnitudeNumerics432
import OriginalActualFullMandatoryMagnitudeReserve851

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualGeneratedOwnerData851 ActualGeneratedComponentIntegrated851
  ActualGeneratedSeedGeometry851 ActualSeedOwnerCardinality851 ActualPhysicalRowPriceBinding851
  ActualSixPhysicalRows851 ActualFiniteSU2OverlapU01 ActualInnerUnionReserve851
  ActualOwnerEnergyBinding851 ActualSelectedEnergyRoster851 ActualCompulsoryOwnerFinal851
  ActualGeneratedOwnerModulus851 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
  ActualGeneratedAffineMask851 ActualOwnerNativeAnchorAffineBind851
  ActualOldReverseRawTaggedPredictor432
  ActualOldReversePhysicalOwnerGeometryValues432 ActualPredictorTrueMean851 NativeSchwartz
open ActualChosenSeedSector851 ActualInnerOwnerRefinement851 ActualInnerUnionMagnitude851
  ActualOwnerAllFlaggedMagnitude851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "h0" => actualFirstIdentityChannel432
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (cutC:Paper.Lattice M)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)
variable (cut:ℕ)(r:ℝ)(tree:Link N.val→Bool)
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "Ref" => actualOldAllChannelCopiedInput432 T steps row v V cutC hnz cut
local notation "Xref" => Ref h0
local notation "sites" => generatedSeedSites Xref step.L (fun x=>x) Sf Sn Bad
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
variable (used:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Rows0" => actualOldOrdinarySelectedRowsOnPhysicalChart432 T steps row v cutC hnz cut
  sites r tree UF dchart cfrozen χfrozen
local notation "Held" => actualOldOrdinaryNativeHeldChart432 N M step.L V sites r tree
  Rows0 used UF unused y hy cutF
variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered:Site N.val→Bool)
local notation "Geo" => actualOldReverseHeldTrueOwnerGeometry432 T steps row v cutC hnz cut sites r tree anchorsTag covered
local notation "Frozen" => actualOldReverseFrozenRoster432 sites r step.L tree
local notation "Active" => actualActiveLink sites step.L r tree
local notation "Amat" => fullSelectedGram (Held).w (Held).rows
local notation "Windows0" => actualOldReversePhysicalAllWindows432 (N:=N) step.L r
variable (j0:ℝ)(β:ℂ)(Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
variable (bad:(used→ℝ)→Site N.val→Bool)(rlink:(used→ℝ)→Link N.val→ℝ)
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box0" => (Fin 4→Fin step.L)
local instance : Nonempty Box0:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)
variable (decode:Link M.val→(Fin step.J→Box0)→TagB)
variable (δF δQ Cn:ℝ)(hδ:δQ≤1)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "RawGeo" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
local notation "Moving" => actualOldReverseHeldTaggedMovingInput432 (RawGeo) (Held) a b hδ
  steps step row v V cutC cut
local notation "SiteOK" => (fun (_:Unit)=>rawSiteOK432 (RawGeo))
local notation "Eligible" => (fun (_:Unit)=>rawSiteEligible432 (RawGeo))
local notation "BondOK" => (fun (_:Unit)=>rawBondOK432 (RawGeo))
local notation "Val" => actualOldReverseHeldWeightedOwnerValues432 (Held) (Moving) j0 β Aflat
  step.L r χ rho δ W cchart Sf Sn covered bad Active rlink
  step.J SiteOK Eligible BondOK decode (fun _=>()) a b

/-- Exact actual held old mandatory product with a genuine physical
packet (subset of actual registered coarse faces). Each owner supplies
the preceding actual magnitude-numerics subtype on this SAME Geo, Val
and Used z, only when the actual full compulsory product is nonzero.
A failed owner gives zero directly, never a fictitious global H1 gate. -/
theorem actualOldReverseHeldTaggedFullMandatoryMagnitude432
    (z:used→ℝ)(hr:1≤r)(hBad:Bad=actualOutputBadSites Xref)
    (c μ λ:ℝ)(ht:0<v.t)(hμ:0≤μ)(hβ:0≤β.re)(hλ0:0≤λ)(hλ:λ≤β.re*μ*v.t/2)
    (P:Finset C)
    (bankLive:letI:=Classical.decEq (originalFullSeedComponent851 sites r)
      (∏owner∈Finset.univ.image (originalFullSeedOwner851 sites r),
        actualGeneratedOwnerProduct sites r owner (Geo).fine (Geo).noise (Geo).coarse (Geo).compl (Geo).affine
        ((Val).rows z) (Geo).w (Geo).selected ((Val).cur z) ((Val).mean z) β Frozen (Geo).fsite
        ((Val).sg z) (Geo).anchorsDe anchorsTag (Geo).anchorsPr (Geo).kindPr
        ((Val).detLog z) ((Val).likelihood z) ((Val).profile z))≠0→
      ∀owner:originalFullSeedComponent851 sites r,
      {n:GeneratedOwnerNumerics sites r owner (Geo).fine (Geo).noise (Geo).coarse (Geo).compl (Geo).affine
        ((Val).rows z) (Geo).w (Geo).selected ((Val).cur z) ((Val).mean z) β Frozen (Geo).fsite
        ((Val).sg z) (Geo).anchorsDe anchorsTag (Geo).anchorsPr (Geo).kindPr
        ((Val).detLog z) ((Val).likelihood z) ((Val).profile z) c v.t //
        c*v.t^2*(nativeOwnerCount sites r owner:ℝ)+
        μ*v.t*ownedFlaggedMagnitude Xref (actualInnerUnionMask sites r owner) (fun f=>toNativeSite f.1)≤n.E-n.L})
    (cap:ℝ)(hcap:2*r≤10*r-cap)
    (hFpot:∀h p e,e∈actualOldOrdinaryPhysicalFinePotential432 cutF h cut p→
      dist ((Geo).fine h p) (nativeCenteredParent (m:=M.val) step.L e.1)≤cap)
    (hBpot:∀h p e,e∈T.physicalDQReads h p→
      dist ((Geo).noise h p) (nativeCenteredParent (m:=M.val) step.L e.1)≤cap):
    letI:=Classical.decEq (originalFullSeedComponent851 sites r)
    Real.exp (λ*flaggedMagnitude Xref P)*
      ‖∏owner∈Finset.univ.image (originalFullSeedOwner851 sites r),
        actualGeneratedOwnerProduct sites r owner (Geo).fine (Geo).noise (Geo).coarse (Geo).compl (Geo).affine
        ((Val).rows z) (Geo).w (Geo).selected ((Val).cur z) ((Val).mean z) β Frozen (Geo).fsite
        ((Val).sg z) (Geo).anchorsDe anchorsTag (Geo).anchorsPr (Geo).kindPr
        ((Val).detLog z) ((Val).likelihood z) ((Val).profile z)‖≤
      Real.exp (-(β.re*c*v.t^2/2)*(Fintype.card (actualChosenSeeds Sf Sn Bad):ℝ)):=by
  classical
  by_cases hb:(∏owner∈Finset.univ.image (originalFullSeedOwner851 sites r),
        actualGeneratedOwnerProduct sites r owner (Geo).fine (Geo).noise (Geo).coarse (Geo).compl (Geo).affine
        ((Val).rows z) (Geo).w (Geo).selected ((Val).cur z) ((Val).mean z) β Frozen (Geo).fsite
        ((Val).sg z) (Geo).anchorsDe anchorsTag (Geo).anchorsPr (Geo).kindPr
        ((Val).detLog z) ((Val).likelihood z) ((Val).profile z))=0
  · rw [hb,norm_zero,mul_zero]
    exact (Real.exp_pos _).le
  let bank:=bankLive hb
  let Mag:=fun owner:originalFullSeedComponent851 sites r=>
    ownedFlaggedMagnitude Xref (actualInnerUnionMask sites r owner) (fun f=>toNativeSite f.1)
  have hM:∀owner,0≤Mag owner:=by
    intro owner
    unfold Mag ownedFlaggedMagnitude flaggedMagnitude
    exact Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _)
  have hN:∀owner,0<nativeOwnerCount sites r owner:=by
    intro owner
    refine nativeOwnerNonempty sites r owner ?_
    -- Full connected components are the quotient of the genuine seed type.
    induction owner using Quotient.inductionOn with
    | _ s=>exact ⟨s,rfl⟩
  have hPacket:=actualOldRegisteredPacketMagnitudeOwned432 Xref Sf Sn Bad hBad sites
    (fun s x hx=>by simp [generatedSeedSites,hx]) (fun _=>⟨rfl,rfl,rfl⟩) r (by linarith) P
  have hNoInner:∀owner h p,actualInnerUnionMask sites r owner ((Geo).affine h p)=true→(Geo).selected h p=false:=by
    intro owner h p hp
    exact actualOldReverseSignedChartNoInner432 Ref cutF cutC sites r cap step.L hcap tree
      (fun h=>actualOldOrdinaryPhysicalFinePotential432 cutF h cut) T.physicalDQReads
      (fun _ p=>p.1) (fun _=>(1/384:ℝ)) Frozen (Geo).fsite (Geo).anchorsDe anchorsTag
      (Geo).anchorsPr (Geo).kindPr hFpot hBpot owner h p hp
  have hw:∀h,0≤(Geo).w h:=by intro h; change 0≤(1/384:ℝ); norm_num
  have hcount:Fintype.card H=384:=by decide
  have hsum:∑h,(Geo).w h=1:=by
    change (∑h:H,(1/384:ℝ))=1
    simp [hcount]
    norm_num
  exact actualFullMandatoryMagnitudeReserve (Geo) (Val) (by linarith) β hβ c v.t μ λ
    (flaggedMagnitude Xref P) ht hμ hλ0 hλ Mag hM hN hPacket hw hsum hNoInner z
    (fun owner=>(bank owner).val) (fun owner=>(bank owner).property)
end
end Step17Source.Occupied.Marked
