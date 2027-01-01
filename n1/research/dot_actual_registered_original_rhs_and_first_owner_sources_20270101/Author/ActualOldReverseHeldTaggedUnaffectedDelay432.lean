import ActualOldReverseHeldTaggedLocalMagnitudeTotalAffected432
import ActualOldSignedInnerCoarseCount432
import ActualOldUnaffectedBoxWeak432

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
local notation "anchorsTag" => (actualOldReverseLikelihoodAnchors432 (m:=M.val))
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
variable (Daff Kbox:ℕ)(Tlarge:ℝ)
local notation "Rbox" => Kbox+6
local notation "k" => actualOldFullBoxCoef432 step.L Kbox Cn δQ
local notation "Lfr" => k*(6*(step.L:ℝ)^4*(2*(Rbox:ℝ)+1)^4)
local notation "Lfc" => 3*k*(256*(1+(Rbox:ℝ))^4)
local notation "Lnr" => (4:ℝ)
local notation "Lnc" => 3*(256*(1+(1:ℝ))^4)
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

local notation "X0" => Moving z h0
variable (Lcap E Bdef c:ℝ)
local notation "CarryCap" => 2*carryCap X Lcap*X.t
local notation "LossCap" => X.cdc*X.tc^4/8+6*CarryCap*E+3*CarryCap^2*Bdef

/-- Same actual unaffected H2 owner. The actual no-large coarse
chord follows from the actual local Box and true unaffected
read roster. The only remaining coupling delay here is a scalar
per-seed inequality, not an assumed owner count/loss bound. -/
theorem actualOldReverseHeldTaggedUnaffectedDelay432
    (hr:1≤r)(C0:originalFullSeedComponent851 sites r)(hAC:inner∈actualInnerOwnersOfFull sites r C0)
    (hlive:actualOldReverseSelectedOwnerFactor432 (Geo) (Val) β C0 z≠0)
    (p:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=(T.sites h0).lift i)
    (hδQ:0<δQ)(hδQ1:δQ<1)(hCnGeo:0≤Cn)(hδpos:0<δ)
    (hχ0:∀u,4≤u→χ u=0)(hχ:∀u,0≤u→u≤1→χ u=1)
    (ht:0<X.t)(hW:0<W)(hM:2≤M.val)(hL2:2≤step.L)
    (hp:0<p)(hJ:0<step.J)(hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤Kbox*step.L)
    (hodd:2*((step.L-1)/2)=step.L-1)(hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (hMember:∀e d,(T.sites h0).lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d)
    (hR:((Kbox+2:ℕ):ℝ)≤r)(hWeak:96*(p:ℝ)^10*(2*δ*v.t)<δF)
    (hRaff:Rbox≤Daff)(hDaff2:2≤Daff)(hT:0≤Tlarge)
    (δc:ℝ)(hFlagSmall:Tlarge*(Lfr+4)≤δc)
    (Rinner:ℕ)(hRinner:2*r≤(Rinner:ℝ))
    (hLcap:0≤Lcap)(hcdc:0≤X.cdc)(hE:0≤E)(hDef:0≤Bdef)(hc:0≤c)
    (hDelay:24*(2*(Rinner:ℝ)+1)^4*LossCap≤c/4*X.t^2):
    (∀q∈Ac\Aff,chord (X.coarseGroup q)≤δc) ∧
      LossCap*((Ac\Aff).card:ℝ)≤c/4*X.t^2*(actualN X Af Ab G δ W:ℝ):=by
  classical
  have hk:0≤k:=by unfold actualOldFullBoxCoef432 actualOldFrameBoxConstant432; positivity
  have hBox:∀q∈Ac,chord (X.coarseGroup q)≤fineBoxValue X box k (q,0)+noiseBoxValue X bd (q,0):=by
    intro q hq
    let x:=actualOldSignedCoarseAnchor432 cutC h q.1
    have hx:Own x=true:=(Finset.mem_filter.mp hq).2
    exact actualOldReverseHeldTaggedLiveSignedBoxFromPhysical432 T steps row v cutC cut r tree Sf Sn Bad
      UF dchart cfrozen χfrozen used unused y hy covered j0 β Aflat χ rho δ W cchart bad rlink
      axialDecode member decode δF δQ Cn hδ a b z h inner hr C0 hAC hlive
      p Kbox eP hLift hδQ hδQ1 hCnGeo hδpos hχ0 ht hM hL2 hp hJ hLarge hSize hodd hcap hMember hR hWeak
      x hx (q,0) 0 (by linarith) (by simp [x])
  have hNoLarge:∀q∈Ac\Aff,chord (X.coarseGroup q)≤δc:=by
    intro q hq
    obtain ⟨hqA,hqNot⟩:=Finset.mem_sdiff.mp hq
    have hh:=actualOldUnaffectedNearbyCoarseWeak432 X step.L cutF cutC h Ac Daff Tlarge q q hqA hqNot
      0 (by simp) Rbox (by exact_mod_cast hRaff) (by exact_mod_cast hDaff2)
      step.hL hNM hodd k hk hT (hBox q hqA)
    exact hh.trans hFlagSmall
  obtain ⟨hSignedU,hSignedV,hSignedQ⟩:=actualOldReverseHeldTaggedSignedInputReads432 RawGeo Held a b hδ
    steps step row v V cutC cut z h
  have hLive:∀l∈generatedProfileRows sites r C0 actualOldOwnerProfileKind432
      (actualOldOwnerProfileAnchors432 Xref step.L covered Active),(Val).profile z l≠0:=
    (actualOldReverseSelectedOwnerLivePrerequisites432 (Geo) (Val) C0 β z hlive).1
  have hProfileF:=actualOldSignedInnerFineChosenProfile432 Xref X0 X step.L Sf Sn Bad r inner C0
    (by linarith) hAC cutF h covered Active χ rho δ W cchart (bad z) (rlink z)
    hLive rfl (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩) hSignedU
  have hProfileB:=actualOldSignedInnerNoiseChosenProfile432 Xref X0 X step.L Sf Sn Bad r inner C0
    (by linarith) hAC cutC h covered Active χ rho δ W cchart (bad z) (rlink z)
    hLive rfl (fun _=>rfl) (fun _=>rfl) hSignedV hSignedQ
  have hCount:=actualOldSignedInnerChosenCount432 Xref X step.L Sf Sn Bad r inner
    (by linarith) cutF cutC h δ W hδpos hW ht
    (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>rfl) χ hχ hProfileF hProfileB
  have hCoverCount:=actualOldSignedInnerCoarseCount432 Xref step.L Sf Sn Bad r inner cutC h Rinner hRinner
  have hAc:((Ac\Aff).card:ℝ)≤24*(2*(Rinner:ℝ)+1)^4*(actualN X Af Ab G δ W:ℝ):=by
    have hh:(Ac\Aff).card≤Ac.card:=Finset.card_le_card Finset.sdiff_subset
    exact_mod_cast hh.trans (hCoverCount.trans (Nat.mul_le_mul_left _ hCount))
  have hcarry:0≤CarryCap:=by unfold carryCap; positivity
  have hLoss:0≤LossCap:=by positivity
  refine ⟨hNoLarge,?_⟩
  calc
    _≤LossCap*(24*(2*(Rinner:ℝ)+1)^4*(actualN X Af Ab G δ W:ℝ)):=
      mul_le_mul_of_nonneg_left hAc hLoss
    _=(24*(2*(Rinner:ℝ)+1)^4*LossCap)*(actualN X Af Ab G δ W:ℝ):=by ring
    _≤_:=mul_le_mul_of_nonneg_right hDelay (by positivity)
end
end Step17Source.Occupied.Marked
