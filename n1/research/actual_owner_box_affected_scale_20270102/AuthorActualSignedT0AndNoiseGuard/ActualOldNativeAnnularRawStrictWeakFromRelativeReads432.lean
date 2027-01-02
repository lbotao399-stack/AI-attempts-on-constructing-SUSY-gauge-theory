import ActualOldNativeRelativeCopyWeakBridge432
import ActualOldNativeRawGoodBondReadRoster432
import ActualOldNativeAnnularRawStrictWeakArcFromBaseReads432
import ActualOldNativeAnyNoiseBondSharpParentBall432
import ActualOldNativeCommonFrameHeldCopyWeakBall432
import ActualOldNativeAnnularPhysicalInsertionChord432
import ActualOldNativeRawSelectedStrictWeakFromPathChord432
import ActualOldNativeRawBondPassFromPathChord432
import ActualOldNativeAllOrdersBasedChordFromLocalGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)
local notation "rev"=>actualOldNativeRawReverseOrderEquiv432


/-- Genuine original full raw held field on a protected comparison
bond, not necessarily globally a small insertion. True Eq(10.6)
relative-copy bounds on its complete successful read roster permit
the same coarse copied local frame, and give actual successful
raw site and bond conditions under the fixed-stage weak radius.
This pays the original unsigned (or appropriately transformed)
side of literal T0 spatial predictor covariance. -/
theorem actualOldNativeAnnularRawStrictWeakFromRelativeReads432(hδQ:δQ≤1)
    (U:Config N.val)(V:Config M.val)(e:Link M.val)(P:ℕ)
    (hLift:∀i j,|T.lift i j|≤(P:ℤ))
    (tc Δ εweak:ℝ)(htc:0≤tc)(hΔ:0≤Δ)
    (hPeriod:2*(2*((step.L+8*P)/step.L)+3)+2<M.val)
    (hPlaquette:∀x:XuGap.ActualFiniteSU2OverlapU01.Site M.val,
      nativeSupDist (toNativeSite e.1) (toNativeSite x)≤2*((step.L+8*P)/step.L)+3+2→
        ∀i j:Fin 4,chord (plaquetteGroup V x i j)≤tc)
    (hRel:∀f∈actualOldNativeRawGoodBondReads432 G e,
      chord (U f*((centeredReplica (n:=N.val) step.L V) f)⁻¹)≤Δ)
    (hsmall:3*((step.L+8*P:ℕ):ℝ)*(6*tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2)+Δ)<1)
    (hpass:3*((step.L+8*P:ℕ):ℝ)*(6*tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2)+Δ)<δF)
    (hstrict:3*((step.L+8*P:ℕ):ℝ)*(6*tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2)+Δ)<εweak)
    (hBond:(25*((step.L+8*P:ℕ):ℝ)*(6*tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2)+Δ))^2/2<δQ):
    rawBondOK432 G U a e∧
    (∀σ:FrameOrder,∀i j:I,∀o:FrameOrder,chord (actualOldOrderedCompactBasedPair432 U
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift σ) i j o)<εweak)∧
    (∀σ:FrameOrder,∀i j:I,∀o:FrameOrder,chord (actualOldOrderedCompactBasedPair432 U
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift σ) i j o)<εweak):=by
  let K:=step.L+8*P
  let D:=2*(K/step.L)+3
  let Ubar:Config N.val:=centeredReplica step.L V
  let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 e.1 D) V
  let gf:=fun x:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>g (physicalParent (m:=M.val) step.L x)
  let δ0:=6*tc*(2*(D:ℝ)+2)
  let δ:=δ0+Δ
  let ε:ℝ:=(K:ℝ)*δ
  have hδ:0≤δ:=by unfold δ δ0;positivity
  have hε:0≤ε:=by positivity
  have hball:=actualOldNativeCommonFrameHeldCopyWeakBall432 (N:=N) (M:=M) step hNM e.1 D hPeriod V tc htc hPlaquette
  obtain ⟨hL,hPair,hRoot⟩:=actualOldNativeSharedLiftWeakPathCap432 T P hLift
  obtain ⟨hP,hR,hS⟩:=actualOldNativeAnyNoiseBondSharpParentBall432 (hNM:=hNM) T e P hLift member
  have hread(f:Link N.val)(hf:f∈actualOldNativeRawGoodBondReads432 G e)
      (hb:f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite e.1) D):
      chord (actualOldLocalGaugeField432 gf U f)≤δ:=by
    have h:=actualOldNativeRawWeakFromRelativeCopy432 gf U Ubar f Δ δ0 (hRel f hf) (hball.1 f hb)
    simpa only [δ,add_comm] using h
  apply actualOldNativeRawSelectedStrictWeakFromPathChord432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn gf U a hδQ e ε εweak hε
    (by simpa only [ε,δ,δ0,K,D,mul_assoc] using hsmall)
    (by simpa only [ε,δ,δ0,K,D,mul_assoc] using hpass)
    (by simpa only [ε,δ,δ0,K,D,mul_assoc] using hstrict)
    (by simpa only [ε,δ,δ0,K,D,mul_assoc] using hBond)
  · intro y hy i j o
    unfold rawPair432
    refine (actualOldLocalWeakRouteChord432 _ _ _ δ hδ ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hPair i j o) hδ)
    intro f hf
    exact hread f (actualOldNativeRawGoodBondPairReads432 G e y (by simpa using hy) i j o f hf)
      (hP y (by simpa using hy) i j o f hf)
  · intro y hy i o
    unfold rawRoot432
    refine (actualOldLocalWeakRouteChord432 _ _ _ δ hδ ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hRoot i o) hδ)
    intro f hf
    have hm:f∈actualOldNativeRawGoodBondReads432 G e:=by
      unfold actualOldNativeRawGoodBondReads432
      apply Finset.mem_union_left
      rcases (show y=e.1∨y=advance e.1 e.2 by simpa using hy) with hy0|hy0
      · subst y
        exact Finset.mem_union_left _ (actualOldNativeRawRootReadMem432 G e.1 i o f hf)
      · subst y
        exact Finset.mem_union_right _ (actualOldNativeRawRootReadMem432 G (advance e.1 e.2) i o f hf)
    rw [actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y] at hf
    exact hread f hm (hR y (by simpa using hy) i o f hf)
  · intro j
    refine (actualOldLocalWeakRouteChord432 _ _ _ δ hδ ?_).trans
      (mul_le_mul_of_nonneg_right (by simpa using (show (step.L:ℝ)≤K by exact_mod_cast hL)) hδ)
    intro f hf
    exact hread f (actualOldNativeRawGoodBondLineReads432 G e j f hf) (hS j f hf)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRawStrictWeakFromRelativeReads432
