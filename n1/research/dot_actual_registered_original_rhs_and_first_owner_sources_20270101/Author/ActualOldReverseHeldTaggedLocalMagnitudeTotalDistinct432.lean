import B7ActualOldReverseHeldTrueOwnerGeometryTotal432
import ActualOldReverseHeldTaggedEnergyReceipt432
import ActualOldLocalOwnerRawMagnitudeLocalBox432
import ActualOldSignedInnerChosenLive432

/-! Total copied reference on the same original local-protected chart.
The actual independent of copied Qbar raw Moving and tagged likelihood
are unchanged. B7's actual total copied chart and exact selected
protected row read supply the needed genuine local nonzero only;
off-needed zero copied mean has fixed identity proof completion.
Numerical local row/strict read receipts remain explicit. Source-only. -/
/-! Naming repair only: the affected noise-loss coefficient
CnoiseLoss is distinct from the actual fixed raw frame geometry Cn.
Same exact mathematical receiver and physical source. No native replay. -/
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
open ActualOldReverseOwnerEnergyReentry432 ActualOldReverseSignedAnnularPhysicalDelay432
  ActualOldReverseAnnularPhysicalDelay432 ActualNativeOwnerRawReserve851 ActualAnnularAffineReserve851
  ActualNativeCurvatureChord851
open ActualChosenSeedSector851 ActualInnerOwnerRefinement851 ActualInnerUnionMagnitude851
  ActualOwnerAllFlaggedMagnitude851 ActualLocalOwnerRawSeed851 ActualCompleteFineReserve851
  ActualNativeOwnerSeedCount851 ActualAffectedCoarseBoxPrice851 ActualNativeOwnerFineCount851
  ActualNativeReserveFromCarry851 ActualNativeOwnerSupport851 ActualVeryLargeSeedPrice851 ActualOwnerLossPartition851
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
variable (cut:ℕ)(r:ℝ)(tree:Link N.val→Bool)
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "Ref" => actualOldAllChannelCopiedInputTotal432 T steps row v V cutC cut
local notation "Xref" => Ref h0
local notation "sites" => generatedSeedSites Xref step.L (fun x=>x) Sf Sn Bad
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
variable (used:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Rows0" => actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC cut
  sites r tree UF dchart cfrozen χfrozen
local notation "Held" => actualOldOrdinaryNativeHeldChart432 N M step.L V sites r tree
  Rows0 used UF unused y hy cutF
variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered:Site N.val→Bool)
local notation "Geo" => actualOldReverseHeldTrueOwnerGeometryTotal432 T steps row v cutC cut sites r tree anchorsTag covered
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


variable (z:used→ℝ)(h:H)(inner:ActualInnerComponent sites r)
variable (Daff Rbox:ℕ)(Tlarge:ℝ)
local notation "X" => Moving z h
local notation "Own" => actualInnerMask sites r inner
local notation "Af" => rawOwned Own ((Geo).fine h)
local notation "Ab" => rawOwned Own ((Geo).noise h)
local notation "Ac" => rawOwned Own ((Geo).coarse h)
local notation "Ak" => rawOwned Own ((Geo).compl h)
local notation "G" => actualOldInnerFlagSites432 Xref step.L Sf Sn Bad r inner
local notation "Aff" => actualOldSignedAffectedFace432 X step.L cutF cutC h Ac Daff Tlarge
local notation "box" => actualOldRegisteredFineBox432 step.L Rbox
local notation "bd" => actualOldCoarseBoundarySet432
local notation "med" => actualOldFlagMedWitness432 cutC h
local notation "fine" => actualOldFlagFineWitness432 step.L cutF h Rbox
local notation "noise" => actualOldFlagNoiseWitness432 cutC h
local notation "Kinc" => (2*(Rbox+6)+1)^4

/-- Literal local count+magnitude raw bound of the same selected
held table. Every set is the actual signed H2 mask, actual affected
cut neighborhood, or actual original physical flag/Box roster.
Numerical row estimates are expressed on the specific moving field
and not as an independent local owner bound. -/
theorem actualOldReverseHeldTaggedLocalMagnitudeTotalDistinct432
    (hr:1≤r)(hBad:Bad=actualOutputBadSites Xref)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hVread:X.V=actualOldOrdinarySignedNativeField432 M cutC Xref.V h)
    (hδpos:0<δ)(hχ:∀u,0≤u→u≤1→χ u=1)
    (C0:originalFullSeedComponent851 sites r)(hAC:inner∈actualInnerOwnersOfFull sites r C0)
    (hSignedU:X.U=actualOldOrdinarySignedNativeField432 N cutF ((Moving z h0).U) h)
    (hSignedV:X.V=actualOldOrdinarySignedNativeField432 M cutC ((Moving z h0).V) h)
    (hSignedQ:X.Q=actualOldOrdinarySignedNativeField432 M cutC ((Moving z h0).Q) h)
    (hLive:∀l∈generatedProfileRows sites r C0 actualOldOwnerProfileKind432
      (actualOldOwnerProfileAnchors432 Xref step.L covered Active),(Val).profile z l≠0)
    (δc Lcap Bfine Bnoise Cpath Cf CnoiseLoss Ca CarryCap E Bdef c:ℝ)
    (hcd:0≤X.cd)(hκ:0≤X.κ)(hcdc:0≤X.cdc)(hbf:0≤X.bf)(ht:0<X.t)(hs:0<X.rsel)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hL:0≤Lcap)(hBf:0≤Bfine)(hBn:0≤Bnoise)(hC:0≤Cpath)(hδc:δc≤1)(hbc:X.bc≤X.cdc/8)
    (hδf:0≤δ)(hW:0<W)(hc:0≤c)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hMf:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤Bfine)
    (hMn:∀ b:B,∀ a:Fin 3,∑ q:CC C,|X.M (.inr (b,a)) q|≤Bnoise)
    (hpreQuad:24*Bfine*carryCap X Lcap≤Real.sqrt X.cd*δ)
    (hpreLinear:12*Bfine*carryCap X Lcap*Real.sqrt X.cd≤X.bf)
    (hpreOmit:24*Bfine*carryCap X Lcap*Cpath*(nativeCountCap X+1)≤X.bf)
    (hpreNoise:24*Bnoise*carryCap X Lcap≤Real.sqrt X.κ*W)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath)
    (hd:∀ p q:F,X.df p q=faceDist (fineAnchor X) p q)
    (hOwner:∀ p∈D X,p∈Af→∃ q∈S X,q∈Af ∧ p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t)))
    (hClosure:∀ p∈D X∩Af,∀ a:Fin 3,∀ q:F×Fin 3,
      q.1∉Af→X.t<chord (X.fineGroup q.1)→X.ell (p,a) q=0)
    (hT:0<Tlarge)(htT:X.t≤Tlarge)(hWT:W*X.t≤Tlarge)(hVeryNoise:2*W*X.t≤Tlarge)
    (hCountW:c*(Kinc+1:ℝ)≤X.cd*δ^2/4)(hCountF:c*(Kinc+1:ℝ)≤X.bf/4)(hCountB:c*(Kinc+1:ℝ)≤X.κ*W^2/4)
    (hCountC:c*(Kinc+1:ℝ)*X.t^2≤X.cdc/4*X.tc^2)
    (hV:0≤CarryCap)(hCarry:∀ q:CC C,|carry X.eval q|≤CarryCap)
    (hSmall:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,
      |(X.eval.Mᵀ *ᵥ eAll X.eval) (q,i,a)-X.eval.coarse (q,i,a)|≤E)
    (hDef:∀ q∈Ac\Aff,∀ i:Fin 2,∀ a:Fin 3,∑ p:CC C,|defectMatrix X.eval (q,i,a) p|≤Bdef)
    (hNoLarge:∀ q∈Ac\Aff,chord (X.coarseGroup q)≤δc)
    (hCf:0≤Cf)(hCn:0≤CnoiseLoss)(hCa:0≤Ca)(hFine:Cf≤X.bf/16)(hNoise:CnoiseLoss/(2*W)≤X.κ/16)
    (hLargeFine:Ca*X.t≤(X.bf/16)*Tlarge)(hLargeNoise:Ca*X.t^2≤(X.κ/16)*Tlarge^2)
    (hNumericalAffected:(∑ q∈Aff,(coarseLoss X δc q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|))≤
      Cf*fineLinear X Af+CnoiseLoss*X.t*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))+
      Ca*X.t^2*((veryFine X Af Tlarge).card:ℝ)+Ca*X.t^2*((veryNoise X Ab Tlarge).card:ℝ))
    (hDelayedUnaffected:(X.cdc*X.tc^4/8+6*CarryCap*E+3*CarryCap^2*Bdef)*((Ac\Aff).card:ℝ)≤
      c/4*X.t^2*(actualN X Af Ab G δ W:ℝ))
    -- Literal direct (10.5) Box geometry and native column prices on the
    -- SAME physical owner, now retaining the sum of all flagged faces.
    (k μ Lfr Lfc Lnr Lnc:ℝ)
    (hk:0≤k)(hμ:0≤μ)(hLfr:0≤Lfr)(hLfc:0≤Lfc)(hLnr:0≤Lnr)(hLnc:0≤Lnc)
    (hBox:∀ z:C×Fin 3,z.1∈Ac→chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
    (hFr:∀ z:C×Fin 3,∑ p:F,|fineBoxCoef box k p z|≤Lfr)
    (hFc:∀ p∈Af,X.t<chord (X.fineGroup p)→∑ z:C×Fin 3,|fineBoxCoef box k p z|≤Lfc)
    (hNr:∀ z:C×Fin 3,∑ b:B,|noiseBoxCoef bd b z|≤Lnr)
    (hNc:∀ b∈Ab,2*W*X.t<chord (X.noiseGroup b)→∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤Lnc)
    (hOwnF:∀ q∈Ac,∀ p∈box q,X.t<chord (X.fineGroup p)→p∈Af)
    (hOwnB:∀ q∈Ac,∀ b∈bd q,2*W*X.t<chord (X.noiseGroup b)→b∈Ab)
    (hBoxSmall:X.t*Lfr+(2*W*X.t)*Lnr≤δc/2)
    (hMedium:μ*X.t≤X.cdc*X.tc/4)(hFineMag:μ*(2*Lfc)≤X.bf/4)
    (hNoiseMag:μ*(Lnc/W)≤X.κ/4)
    (hFlagSmall:Tlarge*(k*(6*(step.L:ℝ)^4*(2*(Rbox:ℝ)+1)^4)+4)≤δc):
    c/8*v.t^2*((actualInnerSeeds sites r inner).card:ℝ)+
      μ/8*v.t*ownedFlaggedMagnitude X Own ((Geo).coarse h)≤
      rawOwnedEnergy Own ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h):=by
  classical
  have hA:Aff⊆Ac:=Finset.filter_subset _ _
  have hProfileF:∀s∈actualInnerSeeds sites r inner,∀p:F,s.val=.inl p→
      largeProfile χ (δ*X.t) (chord (X.fineGroup ((actualOldSignedNativeFaceEquiv432 cutF h).symm p)))≠0:=by
    intro s hs p hp
    exact actualOldSignedInnerFineChosenProfile432 Xref (Moving z h0) X step.L Sf Sn Bad
      r inner C0 (by linarith) hAC cutF h covered Active χ rho δ W cchart (bad z) (rlink z)
      hLive rfl (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩) hSignedU s hs p hp
  have hProfileB:∀s∈actualInnerSeeds sites r inner,∀b:B,s.val=.inr (.inl b)→
      largeProfile χ (W*X.t) (chord (X.noiseGroup ((actualOldSignedNativeStoredEquiv432 cutC h).symm b)))≠0:=by
    intro s hs b hb
    exact actualOldSignedInnerNoiseChosenProfile432 Xref (Moving z h0) X step.L Sf Sn Bad
      r inner C0 (by linarith) hAC cutC h covered Active χ rho δ W cchart (bad z) (rlink z)
      hLive rfl (fun _=>rfl) (fun _=>rfl) hSignedV hSignedQ s hs b hb
  have hCount:=actualOldSignedInnerChosenCount432 Xref X step.L Sf Sn Bad r inner
    (by linarith) cutF cutC h δ W hδpos hW ht
    (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>rfl) χ hχ hProfileF hProfileB
  have hCountR:((actualInnerSeeds sites r inner).card:ℝ)≤actualN X Af Ab G δ W:=by
    exact_mod_cast hCount
  have hCover:=actualOldSignedFlagCover432 Xref X step.L cutF cutC h Sf Sn Bad r inner
    Rbox Tlarge δc k hBad (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩)
    hVread rfl hr step.hL hNM hodd hT.le hk hFlagSmall
    (fun q hq zz hz=>hBox zz (hz.symm ▸ hq))
    (fun q hq p hp hh=>hOwnF q hq p hp (lt_of_le_of_lt htT hh))
    (fun q hq b hb hh=>hOwnB q hq b hb (hVeryNoise.trans_lt hh))
  have hMed:∀q∈mediumSet X Ac δc,(med q).card≤Kinc:=by
    intro q hq
    exact (ballCard 4 _).trans (Nat.pow_le_pow_left (by omega) _)
  have hFineFlag:∀p∈veryFine X Af Tlarge,(fine p).card≤Kinc:=by
    intro p hp
    exact (ballCard (Rbox+4) _).trans (Nat.pow_le_pow_left (by omega) _)
  have hNoiseFlag:∀b∈veryNoise X Ab Tlarge,(noise b).card≤Kinc:=by
    intro b hb
    exact (ballCard 6 _).trans (Nat.pow_le_pow_left (by omega) _)
  have hFace:Function.Injective (fun p:F=>(X.fx p,X.fμ p,X.fν p)):=
    actualOldRegisteredFaceKeyInjective432 N.val
  have hRaw:=XuGap.ActualLocalOwnerClosureRawMagnitude851.actualOldLocalOwnerRawMagnitudeLocalBox432
    X Af Ab Ac Aff Ak G δ W δc Lcap Bfine Bnoise Cpath Tlarge Cf CnoiseLoss Ca CarryCap E Bdef c Kinc
    med fine noise hcd hκ hcdc hbf ht hs hTc hfit hL hBf hBn hC hδc hbc hδf hW hc
    hell hMf hMn hpreQuad hpreLinear hpreOmit hpreNoise hrow hcol hFace hd hOwner hClosure
    hT htT hWT hCover hMed hFineFlag hNoiseFlag hCountW hCountF hCountB hCountC hA hV hCarry
    hSmall hDef hNoLarge hCf hCn hCa hFine hNoise hLargeFine hLargeNoise hNumericalAffected
    hDelayedUnaffected box bd k μ Lfr Lfc Lnr Lnc hk hμ hLfr hLfc hLnr hLnc
    hBox hFr hFc hNr hNc hOwnF hOwnB hBoxSmall hMedium hFineMag hNoiseMag
  have hMon:=mul_le_mul_of_nonneg_left hCountR (show 0≤c/8*X.t^2 by positivity)
  rw [←actualRawOwnedNative X Own ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h)] at hRaw
  exact le_trans (add_le_add_right hMon _) hRaw

end
end Step17Source.Occupied.Marked
