import ActualOldNativeOwnerActualWeightedAffineRebind432
import ActualOldNativeCanonicalSelectedNoInnerStage432
import OriginalActualSelectedEnergyRoster851
import ActualOldNativeOwnerCompulsoryEnergyExponent432
import ActualOldReverseOwnerEnergyReentry432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualOwnerNativeAnchorAffineBind851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualGeneratedOwnerData851
open XuGap.ActualSelectedEnergyRoster851 XuGap.ActualSeedOwnerCardinality851 XuGap.ActualOwnerEnergyBinding851
open XuGap.ActualOwnerEnergyExponential851 XuGap.ActualInnerUnionReserve851 XuGap.NativeSchwartz
open XuGap.ActualInnerOwnerRefinement851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualAnnularAffineReserve851 XuGap.ActualNativeOwnerRawReserve851
  XuGap.ActualWeightedAnnularNative851 XuGap.ActualOldReverseOwnerEnergyReentry432
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b7OwnerAssemblyNeZeroN : NeZero N.val:=⟨N.ne_zero⟩
local instance b7OwnerAssemblyNeZeroM : NeZero M.val:=⟨M.ne_zero⟩
local instance b7OwnerAssemblyMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)(cut:ℕ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "sel"=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag
local notation "fine"=>actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L
local notation "noise"=>actualOldNativeOwnerNoiseAnchor432 (M:=M)

local notation "coarse"=>actualOldNativeOwnerCoarseAnchor432 (M:=M)
local notation "compl"=>actualOldNativeOwnerComplementAnchor432 (M:=M)
local notation "affine"=>fun (h:H) (b:IR)=>actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)
local notation "w"=>fun (_:H)=>(1/384:ℝ)

/-- The actual signed row bank feeds the original weighted owner energy reentry.
There is no free hInner/hAnn after the actual inner and outer row receipts.
Selected held affine rows are reentered with exactly one weight; unselected
fill values do not contribute. The caller supplies the actual moving Input. -/
theorem actualOldNativeOwnerFullEnergyFromRows432
    (o:originalFullSeedComponent851 sites r)
    (hLift:∀h i k,|(T h).lift i k|≤((step.J+3)*step.L:ℕ))
    (hr:200+12*((step.J+3:ℕ):ℝ)≤r)
    (hcut:(cut:ℝ)≤(step.L:ℝ)*r)
    (X:H→Input (n:=N.val) (m:=M.val) (F:=RegisteredFace N.val) (B:=RegisteredBond M.val)
      (C:=RegisteredFace M.val) (K:=RegisteredComplement M.val))
    (cur mean:H→IR→ℝ)(βc:ℂ)(c0 t A E Vcap Dm Dg:ℝ)(hc:0≤c0)(hβ:0≤βc.re)
    (affF:H→RegisteredFace N.val→Fin 2→Fin 3→ℝ)(affB:H→RegisteredBond M.val→Fin 3→ℝ)
    (hf:∀h p i c,sf h p=true → affF h p i c=cur h (.inl (p,i,c))/Real.sqrt (1/384:ℝ))
    (hb:∀h q c,sb h q=true → affB h q c=cur h (.inr (q,c))/Real.sqrt (1/384:ℝ))
    (hLocal:∀ h Cinner, Cinner∈actualInnerOwnersOfFull sites r o → 
      c0*t^2*((actualInnerSeeds sites r Cinner).card:ℝ)≤
        rawOwner (X h)
          (rawOwned (actualInnerMask sites r Cinner) (fine h))
          (rawOwned (actualInnerMask sites r Cinner) (noise h))
          (rawOwned (actualInnerMask sites r Cinner) (coarse h))
          (rawOwned (actualInnerMask sites r Cinner) (compl h)))
    (hA:0≤A)(hE:0≤E)(hV:0≤Vcap)
    (hcd:∀ h,0≤(X h).cd)(hκ:∀ h,0≤(X h).κ)(hcdc:∀ h,0≤(X h).cdc)
    (hFine:∀ h p,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (fine h p)=true → 
      chord ((X h).fineGroup p)≤(X h).t ∧ (X h).eval.mask p=true)
    (hFT:∀ h p,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (fine h p)=true → 
      ∀ i a,|trueFineResidual (X h) p i a|≤A)
    (hFA:∀ h p,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (fine h p)=true → 
      ∀ i a,|affF h p i a|≤A)
    (hFE:∀ h p,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (fine h p)=true → 
      ∀ i a,|trueFineResidual (X h) p i a-affF h p i a|≤E)
    (hBT:∀ h b,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (noise h b)=true → 
      ∀ a,|trueNoiseResidual (X h) b a|≤A)
    (hBA:∀ h b,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (noise h b)=true → 
      ∀ a,|affB h b a|≤A)
    (hBE:∀ h b,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (noise h b)=true → 
      ∀ a,|trueNoiseResidual (X h) b a-affB h b a|≤E)
    (hCoarse:∀ h q,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (coarse h q)=true → 
      chord ((X h).coarseGroup q)≤(X h).tc)
    (hCarry:∀ h (q:CC (RegisteredFace M.val)),|carry (X h).eval q|≤Vcap)
    (hMismatch:∀ h q,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (coarse h q)=true → 
      ∀ i:Fin 2,∀ a:Fin 3,
        |((X h).eval.Mᵀ *ᵥ eAll (X h).eval) (q,i,a)-(X h).eval.coarse (q,i,a)|≤Dm)
    (hDefect:∀ h q,outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) (coarse h q)=true → 
      ∀ i:Fin 2,∀ a:Fin 3,∑ p:CC (RegisteredFace M.val),|defectMatrix (X h).eval (q,i,a) p|≤Dg)
    (hDelay:∀h,annularPhysicalLoss X
      (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o))
        fine noise coarse A E Vcap Dm Dg h≤c0*t^2*(nativeOwnerCount sites r o:ℝ)/4):
    let own:=nativeFullH200Mask sites r o
    let anchor:=energyAnchor fine noise coarse compl affine
    let D:=fun h:H=>(X h).eval
    let reserve:=c0/2*t^2*(nativeOwnerCount sites r o:ℝ)
    reserve≤ownerEnergy own anchor D w sel cur mean ∧
      ‖(∏ l∈physicalOwnerEnergyRows own anchor sel,Complex.exp (-βc*(energyValue D w sel cur mean l:ℂ)))‖≤
        Real.exp (-βc.re*reserve):=by
  classical
  intro own anchor D reserve
  have hr0:0≤r:=by linarith [show 0≤((step.J+3:ℕ):ℝ) by positivity]
  have hw:∀h:H,0≤(1/384:ℝ):=fun _=>by norm_num
  have hsum:∑h:H,(1/384:ℝ)=1:=actualOldNativeOwnerWeightSum432
  obtain ⟨hInner,hAnn,_⟩:=actualOldReverseOwnerEnergyReentry432 sites r hr0 o X
    fine noise coarse compl affF affB sf sb w hw hsum c0 t A E Vcap Dm Dg hc
    hLocal hA hE hV hcd hκ hcdc hFine hFT hFA hFE hBT hBA hBE hCoarse hCarry hMismatch hDefect hDelay
  have hRewrite:=actualOldNativeOwnerActualWeightedAffineRebind432 (hNM:=hNM) T V sites r tag cut
    (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o)) cur affF affB hf hb
  simp_rw [hRewrite] at hAnn
  exact actualOldNativeOwnerCompulsoryEnergyExponent432 (hNM:=hNM) T V sites r tag cut
    o hLift hr hcut D cur mean βc c0 t hc hβ hInner hAnn
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerFullEnergyFromRows432
