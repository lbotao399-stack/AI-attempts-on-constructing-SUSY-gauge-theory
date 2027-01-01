import ActualOldReverseHeldTaggedLocalMagnitudeTotalPhysical432
import ActualOldAffectedJointNumericalPrice432
import ActualOldRegisteredRoughCarryDefect432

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
open ActualAffectedNativeFineSource851 ActualAffectedNativeFineBound851
  ActualAffectedNativeNoiseBound851 ActualAffectedNativeCoarseSource851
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
local notation "Dcut" => ((cut/step.L:ℕ):ℝ)
local notation "CountCap" => (6*(2*(Daff:ℝ)+1)^4)
variable (MfRecv MfSend MnRecv MnSend Nrow Ncol Efrow Efcol Ecrow Eccol Lcap:ℝ)
local notation "CarryFactor" => 2*carryCap X Lcap
local notation "RoughDef" => 1+(MfRecv*MfSend+MnRecv*MnSend)+Ncol*Nrow
local notation "Bf" => 6*MfRecv*max (Real.sqrt X.cd) Efrow
local notation "Bn" => 12*W*MnRecv*Real.sqrt X.κ
local notation "Bc" => 6*max (Real.sqrt X.cdc) Ecrow*(Lfr+8*W)
local notation "Bbox" => Lfr+8*W
local notation "Ff" => 3*MfSend*(Real.sqrt X.cd+Efcol)
local notation "Fc" => (Real.sqrt X.cdc+Eccol)*Lfc
local notation "Nn" => 3*MnSend*Real.sqrt X.κ
local notation "Nc" => (Real.sqrt X.cdc+Eccol)*Lnc
local notation "CF" => CarryFactor*(Ff+Fc)+2*X.bc*Lfc
local notation "CB" => CarryFactor*(Nn+Nc)+2*X.bc*Lnc
local notation "CA" => (X.cdc+3*CarryFactor^2*RoughDef+CarryFactor*(Bf+Bn+Bc)+2*X.bc*Bbox)*CountCap

/-- Original actual affected loss of this very selected physical
inner owner. No hNumericalAffected, no independent hCount/transport/
rough Gram premise. Actual row/column coefficient norms and the
original fixed physical patch/tag/scale receipts are the inputs. -/
theorem actualOldReverseHeldTaggedAffectedPriceTotalPhysical432
    (hr:1≤r)(C0:originalFullSeedComponent851 sites r)(hAC:inner∈actualInnerOwnersOfFull sites r C0)
    (hlive:actualOldReverseSelectedOwnerFactor432 (Geo) (Val) β C0 z≠0)
    (p:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=(T.sites h0).lift i)
    (hδQ:0<δQ)(hδQ1:δQ<1)(hCnGeo:0≤Cn)(hδpos:0<δ)(hδt:2*δ≤1)(hχ0:∀u,4≤u→χ u=0)
    (hM:2≤M.val)(hL2:2≤step.L)(hp:0<p)(hJ:0<step.J)
    (hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤Kbox*step.L)
    (hodd:2*((step.L-1)/2)=step.L-1)(hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (hMember:∀e d,(T.sites h0).lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d)
    (hR:((Kbox+2:ℕ):ℝ)≤r)(hWeak:96*(p:ℝ)^10*(2*δ*v.t)<δF)
    (hRowner:Dcut+(Rbox:ℝ)≤18*r)(hBowner:Dcut+2≤18*r)(hRfine:2*((cut/step.L+1:ℕ):ℝ)≤18*r)
    (hDaff:(Daff:ℝ)≤18*r)(hDframe:Dcut+4≤297*r)
    (ht:0<X.t)(hW:0<W)(htT:X.t≤Tlarge)(hWT:2*W*X.t≤Tlarge)
    (hTc:0≤X.tc)(hfit:X.tc≤2*X.t)(hsmall:X.tc≤Real.sqrt 2)
    (hcd:0≤X.cdc)(hbc:0≤X.bc)
    (hMfRecv:0≤MfRecv)(hMfSend:0≤MfSend)(hMnRecv:0≤MnRecv)(hMnSend:0≤MnSend)
    (hNrow:0≤Nrow)(hNcol:0≤Ncol)(hEfrow:0≤Efrow)(hEfcol:0≤Efcol)(hEcrow:0≤Ecrow)(hEccol:0≤Eccol)
    (hLcap:0≤Lcap)
    (hMFr:∀q:CC C,∑p:FC F,|X.M (.inl p) q|≤MfRecv)
    (hMFc:∀p:FC F,∑q:CC C,|X.M (.inl p) q|≤MfSend)
    (hMNr:∀q:CC C,∑p:BC B,|X.M (.inr p) q|≤MnRecv)
    (hMNc:∀p:BC B,∑q:CC C,|X.M (.inr p) q|≤MnSend)
    (hNr:∀p:K,∑q:CC C,|X.N p q|≤Nrow)
    (hNc:∀q:CC C,∑p:K,|X.N p q|≤Ncol)
    (hEFr:∀p:F,∀a:Fin 3,∑z:F×Fin 3,|X.ell (p,a) z|≤Efrow)
    (hEFc:∀z:F×Fin 3,∑p:F×Fin 3,|X.ell p z|≤Efcol)
    (hECr:∀p:C,∀a:Fin 3,∑z:C×Fin 3,|X.ellc (p,a) z|≤Ecrow)
    (hECc:∀z:C×Fin 3,∑p:C×Fin 3,|X.ellc p z|≤Eccol)
    (hell:∀p:C,∀a:Fin 3,∑q:C×Fin 3,|X.ellc (p,a) q|*Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (δc:ℝ):
    (∀q:CC C,|carry X.eval q|≤CarryFactor*X.t) ∧
      (∑q∈Aff,(coarseLoss X δc q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|))≤
        CF*fineLinear X Af+CB*X.t*(∑b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))+
        CA*X.t^2*((veryFine X Af Tlarge).card:ℝ)+CA*X.t^2*((veryNoise X Ab Tlarge).card:ℝ):=by
  classical
  have hk:0≤k:=by unfold actualOldFullBoxCoef432 actualOldFrameBoxConstant432; positivity
  have hAff:Aff⊆Ac:=Finset.filter_subset _ _
  have hLive:∀l∈generatedProfileRows sites r C0 actualOldOwnerProfileKind432
      (actualOldOwnerProfileAnchors432 X0 step.L covered Active),
      actualOldOwnerProfileValue432 X0 χ rho δ W cchart Sf Sn covered (bad z) Active (rlink z) l≠0:=
    (actualOldReverseSelectedOwnerLivePrerequisites432 (Geo) (Val) C0 β z hlive).1
  obtain ⟨hSignedU,hSignedV,hSignedQ⟩:=actualOldReverseHeldTaggedSignedInputReads432 RawGeo Held a b hδ
    steps step row v V cutC cut z h
  have hRawLive:∀l∈generatedProfileRows sites r C0 actualOldOwnerProfileKind432
      (actualOldOwnerProfileAnchors432
        (registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v ((Held).rawNative z)
          (Held).Ubar V (actualOldReverseHeldRawQ432 RawGeo Held a b hδ z) cut)
        step.L covered Active),
      actualOldOwnerProfileValue432
        (registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v ((Held).rawNative z)
          (Held).Ubar V (actualOldReverseHeldRawQ432 RawGeo Held a b hδ z) cut)
        χ rho δ W cchart Sf Sn covered (bad z) Active (rlink z) l≠0:=by
    simpa [actualOldReverseHeldTaggedMovingInput432,actualOldReverseHeldMovingInput432,
      actualOldOrdinarySignedNativeFieldIdentity432] using hLive
  have hPaths:=actualOldRegisteredSignedAffectedFineNoiseClosure432 (actualOldDiagonalHistory432 steps)
    step row v ((Held).rawNative z) (Held).Ubar V (actualOldReverseHeldRawQ432 RawGeo Held a b hδ z)
    cut cutF cutC h Sf Sn Bad r inner C0 (by linarith) hAC covered Active χ rho δ W cchart
    (bad z) (rlink z) hRawLive ht hδpos hδt hW hχ0 hNM hodd Aff hAff hRfine
  have hCut:∀q∈affectedSlots Aff,∀s:C×Fin 3,coarseCoef X s q≠0→
      dist (actualOldSignedCoarseAnchor432 cutC h q.1.1)
        (actualOldSignedCoarseAnchor432 cutC h s.1.1)≤Dcut:=by
    intro q _ s hn
    exact actualOldRegisteredCoarseCoefPhysicalCut432 (actualOldDiagonalHistory432 steps) step row v
      X.U (actualOldOrdinarySignedNativeField432 N cutF (Held).Ubar h) X.V X.Q cut cutC h s q hn
  have hOwnQ:∀q∈affectedSlots Aff,Own (actualOldSignedCoarseAnchor432 cutC h q.1.1)=true:=by
    intro q hq
    exact (Finset.mem_filter.mp (hAff (Finset.mem_product.mp hq).1)).2
  have hCPaths:=actualOldSignedAffectedBoxOwners432 X0 X cutF cutC h
    (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>rfl) (fun _=>rfl)
    step.L Sf Sn Bad r inner C0 (by linarith) hAC covered Active χ rho δ W cchart (bad z) (rlink z)
    hLive ht hδpos hδt hW hχ0 rfl hSignedU hSignedV hSignedQ
    (affectedSlots Aff) (fun q=>actualOldSignedCoarseAnchor432 cutC h q.1.1) (coarseCoef X)
    Rbox Dcut k step.hL hNM hodd hRowner hBowner hOwnQ hCut
  have hOwnerBox:=actualOldSignedDirectBoxOwners432 X0 X cutF cutC h
    (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>rfl) (fun _=>rfl)
    step.L Sf Sn Bad r inner C0 (by linarith) hAC covered Active χ rho δ W cchart (bad z) (rlink z)
    hLive ht hδpos hδt hW hχ0 rfl hSignedU hSignedV hSignedQ
    Rbox step.hL hNM hodd (by linarith) (by linarith)
  have hBoxC:∀q∈affectedSlots Aff,∀s:C×Fin 3,coarseCoef X s q≠0→
      chord (X.coarseGroup s.1)≤fineBoxValue X box k s+noiseBoxValue X bd s:=by
    intro q hq s hs
    exact actualOldReverseHeldTaggedLiveSignedBoxFromPhysical432 T steps row v cutC cut r tree Sf Sn Bad
      UF dchart cfrozen χfrozen used unused y hy covered j0 β Aflat χ rho δ W cchart bad rlink
      axialDecode member decode δF δQ Cn hδ a b z h inner hr C0 hAC hlive
      p Kbox eP hLift hδQ hδQ1 hCnGeo hδpos hχ0 ht hM hL2 hp hJ hLarge hSize hodd hcap hMember hR hWeak
      (actualOldSignedCoarseAnchor432 cutC h q.1.1) (hOwnQ q hq) s Dcut hDframe (hCut q hq s hs)
  have hBoxD:∀q∈Aff,∀s:C×Fin 3,s.1=q→
      chord (X.coarseGroup s.1)≤fineBoxValue X box k s+noiseBoxValue X bd s:=by
    intro q hq s he
    subst q
    exact actualOldReverseHeldTaggedLiveSignedBoxFromPhysical432 T steps row v cutC cut r tree Sf Sn Bad
      UF dchart cfrozen χfrozen used unused y hy covered j0 β Aflat χ rho δ W cchart bad rlink
      axialDecode member decode δF δQ Cn hδ a b z h inner hr C0 hAC hlive
      p Kbox eP hLift hδQ hδQ1 hCnGeo hδpos hχ0 ht hM hL2 hp hJ hLarge hSize hodd hcap hMember hR hWeak
      (actualOldSignedCoarseAnchor432 cutC h s.1.1) (Finset.mem_filter.mp (hAff hq)).2 s 0 (by linarith) (by simp)
  have hCount:=actualOldSignedAffectedCount432 X step.L cutF cutC h Af Ab Ac Daff Tlarge
    (fun q hq p hp hd=>by
      have hx:Own (actualOldSignedCoarseAnchor432 cutC h q.1)=true:=(Finset.mem_filter.mp hq).2
      have hs:X0.t<chord (X0.fineGroup (actualOldSignedNativeFace432 cutF h p)):=by
        rw [←actualOldRegisteredSignedFineChord432 X0 X cutF h (fun _=>⟨rfl,rfl,rfl⟩)
          (fun _=>⟨rfl,rfl,rfl⟩) hSignedU]
        exact htT.trans_lt hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongFineBoxOwn432 X0 step.L
        Sf Sn Bad r inner C0 (by linarith) hAC covered Active χ rho δ W cchart (bad z) (rlink z)
        hLive ht hδpos hδt hχ0 cutF h (fun _=>⟨rfl,rfl,rfl⟩)
        _ hx p ((by exact_mod_cast hd:dist _ _≤(Daff:ℝ)).trans hDaff) hs⟩)
    (fun q hq b hb hd=>by
      have hx:Own (actualOldSignedCoarseAnchor432 cutC h q.1)=true:=(Finset.mem_filter.mp hq).2
      have hs:2*W*X0.t<chord (X0.noiseGroup (actualOldOrdinarySignedNativeStored432 cutC h b)):=by
        rw [←actualOldRegisteredSignedNoiseChord432 X0 X cutC h (fun _=>rfl) (fun _=>rfl) hSignedV hSignedQ]
        exact hWT.trans_lt hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldSignedStrongNoiseBoxOwn432 X0 step.L
        Sf Sn Bad r inner C0 (by linarith) hAC covered Active χ rho δ W cchart (bad z) (rlink z)
        hLive ht hW hχ0 cutC h (fun _=>rfl)
        _ hx b ((by exact_mod_cast hd:dist _ _≤(Daff:ℝ)).trans hDaff) hs⟩)
  have hCountR:(Aff.card:ℝ)≤CountCap*((veryFine X Af Tlarge).card+(veryNoise X Ab Tlarge).card:ℕ):=by exact_mod_cast hCount
  have hCarry:=actualOldRegisteredCarryCap432 X Lcap hLcap hTc hfit hell
  have hRough:∀q∈Aff,∀i:Fin 2,∀a:Fin 3,∑p:CC C,|defectMatrix X.eval (q,i,a) p|≤RoughDef:=by
    intro q _ i a
    exact actualOldRegisteredRoughDefect432 X (q,i,a) MfSend MfRecv MnSend MnRecv Nrow Ncol
      hMFc (hMFr _) hMNc (hMNr _) hNr (hNc _) hMfSend hMnSend hNrow
  have hPrice:=actualOldAffectedJointNumericalPrice432 X Af Ab Aff (fun _=>rfl)
    (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>rfl) step.L Rbox step.hL hNM k W hk hW.le ht.le
    MfRecv MfSend MnRecv MnSend Efrow Efcol Ecrow Eccol hMfRecv hMfSend hMnRecv hMnSend
    hEfrow hEfcol hEcrow hEccol (fun q _=>hMFr q) hMFc (fun q _=>hMNr q) hMNc
    hEFr hEFc hECr hECc hPaths.1 hPaths.2 hBoxC hCPaths.1 hCPaths.2 hBoxD
    (fun q hq=>hOwnerBox.1 q (hAff hq)) (fun q hq=>hOwnerBox.2 q (hAff hq))
    δc Tlarge CarryFactor RoughDef CountCap hTc hfit hsmall hcd hbc (by positivity) (by positivity)
    (by positivity) hCarry hRough hCountR
  refine ⟨hCarry,?_⟩
  push_cast at hPrice
  nlinarith only [hPrice]
end
end Step17Source.Occupied.Marked
