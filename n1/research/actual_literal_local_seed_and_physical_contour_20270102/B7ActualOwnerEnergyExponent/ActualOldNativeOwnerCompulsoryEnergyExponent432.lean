import ActualOldNativeOwnerActualWeightedAffineRebind432
import ActualOldNativeCanonicalSelectedNoInnerStage432
import OriginalActualSelectedEnergyRoster851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualOwnerNativeAnchorAffineBind851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualGeneratedOwnerData851
open XuGap.ActualSelectedEnergyRoster851 XuGap.ActualSeedOwnerCardinality851 XuGap.ActualOwnerEnergyBinding851
open XuGap.ActualOwnerEnergyExponential851 XuGap.ActualInnerUnionReserve851 XuGap.NativeSchwartz
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b7OwnerEnergyExpNeZeroN : NeZero N.val:=⟨N.ne_zero⟩
local instance b7OwnerEnergyExpNeZeroM : NeZero M.val:=⟨M.ne_zero⟩
local instance b7OwnerEnergyExpMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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

/-- The actual original compulsory energy after the true full-inner
and actual weighted annular receipts on the SAME signed raw row bank.
Literal owner mask, selector clearance and one physical affine weight.
Positive mean is retained. This is the exact energy factor, before
separate frozen/determinant/tag/profile scalar prices. -/
theorem actualOldNativeOwnerCompulsoryEnergyExponent432
    (o:originalFullSeedComponent851 sites r)
    (hLift:∀h i k,|(T h).lift i k|≤((step.J+3)*step.L:ℕ))
    (hr:200+12*((step.J+3:ℕ):ℝ)≤r)
    (hcut:(cut:ℝ)≤(step.L:ℝ)*r)
    (D:H→Rows (RegisteredFace N.val) (RegisteredBond M.val) (RegisteredFace M.val) (RegisteredComplement M.val))
    (cur mean:H→IR→ℝ)(βc:ℂ)(c0 t:ℝ)(hc:0≤c0)(hβ:0≤βc.re)
    (hInner:∀h,c0*t^2*(nativeOwnerCount sites r o:ℝ)≤
      rawOwnedEnergy (actualInnerUnionMask sites r o) (fine h) (noise h) (coarse h) (compl h) (D h))
    (hAnn:-(c0*t^2*(nativeOwnerCount sites r o:ℝ)/4)≤
      ∑h:H,((1/384:ℝ)*rawOwnedEnergy
        (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o))
        (fine h) (noise h) (coarse h) (compl h) (D h)+
        negativeAffine (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o))
          (affine h) (sel h) (cur h))):
    let own:=nativeFullH200Mask sites r o
    let anchor:=energyAnchor fine noise coarse compl affine
    let reserve:=c0/2*t^2*(nativeOwnerCount sites r o:ℝ)
    reserve≤ownerEnergy own anchor D w sel cur mean ∧
      ‖(∏ l∈physicalOwnerEnergyRows own anchor sel,Complex.exp (-βc*(energyValue D w sel cur mean l:ℂ)))‖≤
        Real.exp (-βc.re*reserve):=by
  classical
  intro own anchor reserve
  have hr0:0≤r:=by linarith [show 0≤((step.J+3:ℕ):ℝ) by positivity]
  have hw:∀h:H,0≤(1/384:ℝ):=fun _=>by norm_num
  have hsum:∑h:H,(1/384:ℝ)=1:=actualOldNativeOwnerWeightSum432
  have hSub:∀x,actualInnerUnionMask sites r o x=true → own x=true:=
    fun x hx=>actualInnerInsideH200 sites r hr0 o x hx
  have hNoInner:∀h b,actualInnerUnionMask sites r o (affine h b)=true → sel h b=false:=
    fun h b hb=>actualOldNativeCanonicalSelectedNoInnerStage432 (hNM:=hNM) T V sites r tag cut hLift hr hcut o h b hb
  have hLower:=compulsoryEnergyFromPhysical (actualInnerUnionMask sites r o) own fine noise coarse compl affine
    D w sel cur mean hSub hw hsum hNoInner (c0*t^2*(nativeOwnerCount sites r o:ℝ))
    (c0*t^2*(nativeOwnerCount sites r o:ℝ)/4) hInner hAnn
  have hres:reserve≤ownerEnergy own anchor D w sel cur mean:=by
    apply le_trans _ hLower
    dsimp [reserve]
    nlinarith only [mul_nonneg (mul_nonneg hc (sq_nonneg t)) (show 0≤(nativeOwnerCount sites r o:ℝ) by positivity)]
  refine ⟨hres,?_⟩
  rw [actualSelectedEnergyProduct own anchor D w sel cur mean βc,exactOwnerModulus]
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hres hβ])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerCompulsoryEnergyExponent432
