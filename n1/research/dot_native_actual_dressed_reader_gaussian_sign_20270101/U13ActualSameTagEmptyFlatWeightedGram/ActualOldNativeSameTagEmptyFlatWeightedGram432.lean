import ActualOldNativeSameTagEmptyFlatGramFloor432
import ActualOldNativeSameTagFlatDirectDQBound432
import ActualOldNativeAllChannelCanonicalWeightedCaps432
import ActualOldNativeSelectedGramFromMixedPhysicalRowsUnified432
import ActualOldNativeSameTagEmptyFlatGram432
import ActualOldNativeAllChannelCanonicalFloorFromWeakBallUniform432
import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeSelectedGramBindingUnified432
import ActualOldNativeHeldTreeOneUnified432

/-! Literal original §11.4 same-tag empty-Σ flat reference
matrix, using the original selected A producer at V=1. The same
T topology/order/shared member is used; its frame bank is refitted
by actualOldNativeAffineChosenTable at signed copied V=1, not the
interacting numerical z. There are no frozen links in the empty
seed frame. No independent fit or selected covariance. -/
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualGeneratedAffineMask851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualSelectedGramWindowBinding851 XuGap.Sprint19
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
open scoped BigOperators Matrix
open XuGap.ActualPrincipalPathPower851 XuGap.ActualNativeInverseShell851 XuGap.ActualPhysicalWindowDecay851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualOldNativeAffineChannel432→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)(r:ℝ)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "tree" => actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag

local notation "AA"=>actualOldNativeSameTagEmptyFlatRows432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen
local notation "GG"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen
theorem actualOldNativeSameTagEmptyFlatWeightedGram432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (J:ℕ)(hHist:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκhist:∀s∈steps,κmin≤s.κ)
    (hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (lam ρ ε:ℝ)(hρ:0<ρ)(hlamρ:ρ<lam)(hε:0≤ε)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)
    (hPeriod:2*(5*step.L+12*P)+1<N.val)
    (hMem0:∀e d,member e (decode e d)=(T actualOldNativeAffineIdentityChannel432).member d):
    let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
    let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
        actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
    let RF:=(4:ℝ)/(step.L:ℝ)+2
    let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
    let F0:=12*Real.exp (lam*RF)
    let N0:=3*BQ*Real.exp (lam*RQ)
    let Kmat:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
    let B:=Kmat*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
    let m:=actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) row.cdfine step.κ
    let Bw:ℝ:=B^2+1
    let d:=actualOldNativeColumnDist432 N M step.L
    (GG-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef∧
    (∀i,∑j,weightAbs d ρ GG i j≤Bw)∧(∀j,∑i,weightAbs d ρ GG i j≤Bw):=by
  let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
  let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
      actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
  let RF:=(4:ℝ)/(step.L:ℝ)+2
  let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
  let F0:=12*Real.exp (lam*RF)
  let N0:=3*BQ*Real.exp (lam*RQ)
  let Kmat:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
  let B:=Kmat*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
  let sites:=actualOldNativeEmptySeedSites432 (M:=M)
  have hBQ:0≤BQ:=by dsimp [BQ];positivity
  have hD:∀h e,actualOldNativeAffineSelectNoise432 (hNM:=hNM) T (1:Config M.val) sites r tree h e=true→
      ∀c q,|actualOldDirectReferenceDQValue432 N
        (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L (1:Config M.val)) h)
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T (1:Config M.val) h e) c q|≤BQ:=by
    intro h e _ c q
    apply (actualOldNativeSameTagFlatDirectDQBound432 (hNM:=hNM) T P hLift h e c q).trans
    dsimp [BQ]
    push_cast
    nlinarith [show (0:ℝ)≤step.L from Nat.cast_nonneg _,show (0:ℝ)≤P from Nat.cast_nonneg _]
  obtain ⟨hB,hRA,hCA⟩:=actualOldNativeAllChannelCanonicalWeightedCaps432 (hNM:=hNM)
    T (1:Config M.val) axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag (1:Config N.val) dchart cfrozen χfrozen
    J hHist hJ κmin hmin hκhist hRow P hLift lam ρ BQ hρ.le hlamρ hBQ hlamm hD
  obtain ⟨hGR,hGC⟩:=actualOldNativeSelectedGramFromMixedPhysicalRows432 N M step.L sites r tree AA
    (actualOldNativeAllChannelRowAnchor432 N M step.L) ρ B hρ.le hB hRA hCA
  exact ⟨actualOldNativeSameTagEmptyFlatGramFloor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut
    tag r dchart cfrozen χfrozen P hcd hκ hF hFs hQ (hLift _) hPeriod hMem0,hGR,hGC⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameTagEmptyFlatWeightedGram432
