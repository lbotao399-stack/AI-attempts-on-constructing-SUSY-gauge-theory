import ActualOldNativeRawPlaquetteFineComparisonWeak432
import ActualOldNativeRawTransformedQChord432

/-! Direct actual original Q comparison for one actual held plaquette.
The fine comparison gauge is the same for every actual boundary bond.
The coarse gauge is its restriction to the true fine centres. The
compared Q is the gauge of the ORIGINAL sampled predictor, not an
independently re-evaluated weak predictor. -/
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

def actualOldNativeRawFineComparisonChordCap432(step:ActualOrdinaryHistoryStep)(K:ℕ)(A:ℝ):ℝ:=
  6*A*(2*((2*step.L+2*K+2:ℕ):ℝ)+2)

theorem actualOldNativeOriginalRawPlaquetteCompare432
    (x:RawSite M.val)(i j:Fin 4)(K:ℕ)(hL2:2≤step.L)(hLK:step.L≤K)
    (hLift:∀u:I,(canonicalRoute (T.lift u)).length≤K)
    (hPair:∀u v o,(actualOrderedLiftRoute o (T.lift v-T.lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o (T.lift u)).length≤K)
    (U:Config N.val)(a:RawSite M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
    (A:ℝ)(hA:0≤A)(hP:2*(2*step.L+2*K+2)+2<N.val)
    (hSmall:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1)
    (hPass:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF)
    (hPlaquette:∀z:RawSite N.val,
      nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM x)) (toNativeSite z)≤2*step.L+2*K+4→
      ∀a b:Fin 4,chord (plaquetteGroup U z a b)≤A):
    ∃g:RawSite M.val→SU2,∃Qg:Config M.val,
      (∀e∈actualRouteReads x (physicalPlaquetteRoute i j),
        Qg e=actualOldLocalGaugeField432 g (rawPredictor432 G U a b hδQ) e) ∧
      (∀e∈actualRouteReads x (physicalPlaquetteRoute i j),
        chord (Qg e)≤50*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A):=by
  let D:=2*step.L+2*K+2
  let g1:=actualOldNativeWeakRectangleGauge432 (2*D+2)
    (actualOldNativeWeakBallRoot432 (fineCenter step.L step.hL hNM x) D) U
  let g:RawSite M.val→SU2:=fun y=>g1 (fineCenter step.L step.hL hNM y)
  let Qg:=actualOldLocalGaugeField432 g (rawPredictor432 G U a b hδQ)
  let d:=actualOldNativeRawFineComparisonChordCap432 step K A
  have hd:0≤d:=by dsimp [d,actualOldNativeRawFineComparisonChordCap432];positivity
  refine ⟨g,Qg,(fun _ _=>rfl),?_⟩
  intro e he
  have h:=actualOldNativeRawPlaquetteFineComparisonWeak432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    x i j K hL2 hLK hLift hPair hRoot U A hA hP hPlaquette e he
  obtain ⟨hp,hr,ha,hs,hedge,hface⟩:=h
  change chord (g1 (fineCenter step.L step.hL hNM e.1)*rawPredictor432 G U a b hδQ e*
    (g1 (fineCenter step.L step.hL hNM (advance e.1 e.2)))⁻¹)≤50*(K:ℝ)*d
  exact actualOldNativeOriginalRawTransformedQChord432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    g1 U a b hδQ e K d hd hSmall hPass hLK hPair hRoot hp hr hs

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalRawPlaquetteCompare432
