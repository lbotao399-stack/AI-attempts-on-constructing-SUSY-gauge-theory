import ActualOldNativeOriginalRawPlaquetteCompare432
import ActualOldNativeUnaffectedComparisonBallCaps432

/-! Actual original same-row no-very-large-input predicate supplies
the local hCompare and hNoise consumers in the final held/copied/raw
gauge frame receiver, with exact original shared raw predictor Q.
The fine comparison gauge is proof-only per actual coarse plaquette. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:RawSite M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U Ubar:Config N.val)(W:Config M.val)(a:RawSite M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "Q" => rawPredictor432 G U a b hδQ
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)

theorem actualOldNativeUnaffectedRawPlaquetteCompare432
    (q:RawSite M.val)(D K:ℕ)(R A:ℝ)(hA:0≤A)
    (hL2:2≤step.L)(hLK:step.L≤K)
    (hLift:∀u:I,(canonicalRoute (T.lift u)).length≤K)
    (hPair:∀u v o,(actualOrderedLiftRoute o (T.lift v-T.lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o (T.lift u)).length≤K)
    (hP:2*(2*step.L+2*K+2)+2<N.val)
    (hSmall:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1)
    (hPass:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF)
    (h:actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q R A)
    (hf:((D+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤R)
    (hn:((D+6:ℕ):ℝ)≤R):
    (∀x:RawSite M.val,nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2→
      ∀i j:Fin 4,∃g:RawSite M.val→SU2,∃Qg:Config M.val,
        (∀e∈actualRouteReads x (physicalPlaquetteRoute i j),Qg e=actualOldLocalGaugeField432 g Q e)∧
        (∀e∈actualRouteReads x (physicalPlaquetteRoute i j),
          chord (Qg e)≤50*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A)) ∧
    (∀e:Link M.val,nativeSupDist (toNativeSite q) (toNativeSite e.1)≤D+6→
      chord (W e*(Q e)⁻¹)≤A):=by
  obtain ⟨hF,hN⟩:=actualOldNativeUnaffectedComparisonBallCaps432 S step row v U Ubar W Q cut
    hNM q R A hA D K h hf hn
  refine ⟨?_,hN⟩
  intro x hx i j
  exact actualOldNativeOriginalRawPlaquetteCompare432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    x i j K hL2 hLK hLift hPair hRoot U a b hδQ A hA hP hSmall hPass (hF x hx)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUnaffectedRawPlaquetteCompare432
