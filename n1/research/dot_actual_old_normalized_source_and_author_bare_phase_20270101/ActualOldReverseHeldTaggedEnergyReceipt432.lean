import ActualOldReverseHeldTrueOwnerGeometry432
import ActualOldReverseHeldMovingInput432
import ActualOldReverseHeldRawPredictorSource432
import ActualOldReverseRawPredictorSharedLiftGeometry432
import ActualOldReverseOwnerNumericsWithPhysicalLikelihood432
import ActualOldOwnerAncillaryPhysicalReceipts432
import ActualOldReverseOwnerEnergyReentry432
import ActualOldReverseSignedAnnularPhysicalDelay432
import ActualOldSignedPhysicalFaceEquiv432

/-! Actual held-tagged physical owner energy receipt. From the literal actual selected rows, true signed physical anchor count and local corrected numerical row bounds to exact original inner/annular E,L of the direct owner constructor. No independent hDelay or double affine channel weight. Source-only. -/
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
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{It Seed:Type}[Fintype It][Nonempty It][DecidableEq It][Fintype Seed]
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
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
variable (used:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Rows0" => actualOldOrdinarySelectedRowsOnPhysicalChart432 T steps row v cutC hnz cut
  sites r tree UF dchart cfrozen χfrozen
local notation "Held" => actualOldOrdinaryNativeHeldChart432 N M step.L V sites r tree
  Rows0 used UF unused y hy cutF
local notation "Ref" => actualOldAllChannelCopiedInput432 T steps row v V cutC hnz cut
variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered:Site N.val→Bool)
local notation "Geo" => actualOldReverseHeldTrueOwnerGeometry432 T steps row v cutC hnz cut sites r tree anchorsTag covered
local notation "Frozen" => actualOldReverseFrozenRoster432 sites r step.L tree
local notation "Active" => actualActiveLink sites step.L r tree
local notation "Amat" => fullSelectedGram (Held).w (Held).rows
local notation "Windows0" => actualOldReversePhysicalAllWindows432 (N:=N) step.L r
variable (j0:ℝ)(β:ℂ)(Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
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

/-- Exact registered face key injection from the two actual
sorted axes and physical native site of that row. The signed
oriented-site map in the annular count is independently bijective. -/
theorem actualOldRegisteredFaceKeyInjective432 (n:ℕ)[NeZero n]:
    Function.Injective (fun p:RegisteredFace n=>(p.1,orderedFaceAxis p.2 0,orderedFaceAxis p.2 1)):=by
  intro p q h
  apply Prod.ext (congrArg Prod.fst h)
  apply Subtype.ext
  rw [(actualOldRegisteredFaceAxes432 p.2).1,(actualOldRegisteredFaceAxes432 q.2).1]
  rw [congrArg (fun x=>x.2.1) h,congrArg (fun x=>x.2.2) h]

local notation "OutMask" c => outerOwner (actualInnerUnionMask sites r c) (nativeFullH200Mask sites r c)

/-- Proof-only unweighting for the original annular lemma's
UNWEIGHTED true residual coordinates. Numerical Val continues
to use the literal already weighted L a+f. -/
theorem actualOldReverseHeldTaggedEnergyReceipt432
    (z:used→ℝ)(C0:originalFullSeedComponent851 sites r)(hr:1≤r)
    (bRad Ninc:ℕ)(hL:0<step.L)(hb:200*r≤(bRad:ℝ))(hi:∀s,(sites s).card≤Ninc)
    (Bcap:ℝ)(hBcap:0≤Bcap)(hbr:(bRad:ℝ)≤Bcap*r)
    (c0 A E Vcap Dm Dg A0 E0 V0 M0 G0 tail:ℝ)(hc:0≤c0)
    (hA:0≤A)(hE:0≤E)(hV:0≤Vcap)(hDm:0≤Dm)(hDg:0≤Dg)
    (ht:0≤v.t)(hTail:0≤tail)(hA0:0≤A0)(hE0:0≤E0)
    (hV0:0≤V0)(hM0:0≤M0)(hG0:0≤G0)
    (hA':A≤A0*v.t)(hE':E≤E0*(r^2*v.t^2+tail))(hV':Vcap≤V0*v.t)
    (hM':Dm≤M0*(r^2*v.t^2+tail))(hG':Dg≤G0*(r*v.t+tail))
    (hcd:∀h,0≤(Moving z h).cd)(hκ:∀h,0≤(Moving z h).κ)
    (hcdc:∀h,0≤(Moving z h).cdc)(hTc:∀h,0≤(Moving z h).tc ∧ (Moving z h).tc≤2*v.t)
    (hLocal:∀h inner,inner∈actualInnerOwnersOfFull sites r C0→
      c0*v.t^2*((actualInnerSeeds sites r inner).card:ℝ)≤
      rawOwnedEnergy (actualInnerMask sites r inner) ((Geo).fine h) ((Geo).noise h)
        ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h))
    (hFine:∀h p,(OutMask C0) ((Geo).fine h p)=true→
      chord ((Moving z h).fineGroup p)≤(Moving z h).t ∧ ((Moving z h).eval).mask p=true)
    (hFT:∀h p,(OutMask C0) ((Geo).fine h p)=true→∀i a,|trueFineResidual (Moving z h) p i a|≤A)
    (hFA:∀h p,(OutMask C0) ((Geo).fine h p)=true→∀i a,
      |(Val).cur z h (.inl (p,i,a))/Real.sqrt (1/384:ℝ)|≤A)
    (hFE:∀h p,(OutMask C0) ((Geo).fine h p)=true→∀i a,
      |trueFineResidual (Moving z h) p i a-(Val).cur z h (.inl (p,i,a))/Real.sqrt (1/384:ℝ)|≤E)
    (hBT:∀h b,(OutMask C0) ((Geo).noise h b)=true→∀a,|trueNoiseResidual (Moving z h) b a|≤A)
    (hBA:∀h b,(OutMask C0) ((Geo).noise h b)=true→∀a,
      |(Val).cur z h (.inr (b,a))/Real.sqrt (1/384:ℝ)|≤A)
    (hBE:∀h b,(OutMask C0) ((Geo).noise h b)=true→∀a,
      |trueNoiseResidual (Moving z h) b a-(Val).cur z h (.inr (b,a))/Real.sqrt (1/384:ℝ)|≤E)
    (hCoarse:∀h q,(OutMask C0) ((Geo).coarse h q)=true→chord ((Moving z h).coarseGroup q)≤(Moving z h).tc)
    (hCarry:∀h(q:CC C),|carry (Moving z h).eval q|≤Vcap)
    (hMismatch:∀h q,(OutMask C0) ((Geo).coarse h q)=true→∀i:Fin 2,∀a:Fin 3,
      |((Moving z h).eval.Mᵀ *ᵥ eAll (Moving z h).eval) (q,i,a)-(Moving z h).eval.coarse (q,i,a)|≤Dm)
    (hDefect:∀h q,(OutMask C0) ((Geo).coarse h q)=true→∀i:Fin 2,∀a:Fin 3,
      ∑p:CC C,|defectMatrix (Moving z h).eval (q,i,a) p|≤Dg)
    (hAffine:9*A0*E0*actualOldAnnularCountConstant432 step.L Ninc Bcap*r^4*(r^2*v.t^2+tail)≤(c0/16)*v.t)
    (hQuartic:∀h,2*(Moving z h).cdc*actualOldAnnularCountConstant432 step.L Ninc Bcap*r^4*v.t^2≤c0/16)
    (hMismatchDelay:6*V0*M0*actualOldAnnularCountConstant432 step.L Ninc Bcap*r^4*(r^2*v.t^2+tail)≤(c0/16)*v.t)
    (hDefectDelay:3*V0^2*G0*actualOldAnnularCountConstant432 step.L Ninc Bcap*r^4*(r*v.t+tail)≤c0/16):
    let E:=c0*v.t^2*(nativeOwnerCount sites r C0:ℝ)
    let Loss:=E/4
    (∀h,E≤rawOwnedEnergy (actualInnerUnionMask sites r C0)
        ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h))∧
    (-Loss≤∑h,((1/384:ℝ)*rawOwnedEnergy (OutMask C0)
        ((Geo).fine h) ((Geo).noise h) ((Geo).coarse h) ((Geo).compl h) ((Val).rows z h)+
        negativeAffine (OutMask C0) ((Geo).affine h) ((Geo).selected h) ((Val).cur z h)))∧
    (c0/2*v.t^2*(nativeOwnerCount sites r C0:ℝ)≤E-Loss):=by
  classical
  intro Einner Loss
  let affF:=fun h p i a=>(Val).cur z h (.inl (p,i,a))/Real.sqrt (1/384:ℝ)
  let affB:=fun h b a=>(Val).cur z h (.inr (b,a))/Real.sqrt (1/384:ℝ)
  let sf:=fun h=>actualOldOrdinarySelectFine432 (step:=step)(cutF:=cutF) sites r tree cut h
  let sb:=fun h=>actualOldOrdinarySelectNoise432 T sites r tree h
  have hw:∀h:H,0≤(1/384:ℝ):=by intro h; norm_num
  have hcount:Fintype.card H=384:=by decide
  have hsum:∑h:H,(1/384:ℝ)=1:=by simp [hcount];norm_num
  have hDelay:∀h,annularPhysicalLoss (Moving z) (OutMask C0)
      (Geo).fine (Geo).noise (Geo).coarse A E Vcap Dm Dg h≤
      c0*v.t^2*(nativeOwnerCount sites r C0:ℝ)/4:=by
    intro h
    exact actualOldReverseSignedAnnularPhysicalDelay432 (Moving z) cutF cutC
      sites r hr C0 bRad Ninc step.L hL hNM hb hi Bcap hBcap hbr
      (fun _=>actualOldRegisteredFaceKeyInjective432 N.val)
      (fun _=>Function.injective_id) (fun _=>actualOldRegisteredFaceKeyInjective432 M.val)
      A E Vcap Dm Dg v.t A0 E0 V0 M0 G0 tail c0
      hA hE hV hDm hDg ht hTail hA0 hE0 hV0 hM0 hG0 hA' hE' hV' hM' hG'
      hcdc hTc hAffine hQuartic hMismatchDelay hDefectDelay h
  have hL':∀h inner,inner∈actualInnerOwnersOfFull sites r C0→
      c0*v.t^2*((actualInnerSeeds sites r inner).card:ℝ)≤
        rawOwner (Moving z h)
          (rawOwned (actualInnerMask sites r inner) ((Geo).fine h))
          (rawOwned (actualInnerMask sites r inner) ((Geo).noise h))
          (rawOwned (actualInnerMask sites r inner) ((Geo).coarse h))
          (rawOwned (actualInnerMask sites r inner) ((Geo).compl h)):=by
    intro h inner hi
    rw [←actualRawOwnedNative]
    exact hLocal h inner hi
  have hReceipt:=actualOldReverseOwnerEnergyReentry432 sites r (by linarith) C0
    (Moving z) (Geo).fine (Geo).noise (Geo).coarse (Geo).compl affF affB sf sb
    (fun _=>(1/384:ℝ)) hw hsum c0 v.t A E Vcap Dm Dg hc hL' hA hE hV
    hcd hκ hcdc hFine hFT hFA hFE hBT hBA hBE hCoarse hCarry hMismatch hDefect hDelay
  have hWeight:∀h,weightedPhysicalAffine (1/384:ℝ) (affF h) (affB h)=(Val).cur z h:=
    fun h=>actualOldReverseAlreadyWeightedAffineReceipt432 ((Val).cur z h)
  simpa only [hWeight] using hReceipt
end
end Step17Source.Occupied.Marked
