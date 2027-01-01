import ActualOldNativeMismatchReadFromBall432
import ActualOldNativeRawPairReverse432
noncomputable section
set_option maxHeartbeats 2000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators
set_option quotPrecheck false
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I) (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W:Config M.val)
variable (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (R Rf Rc:ℕ)
variable (δ:ℝ)(K:ℕ)
local notation "row" => actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
local notation "S" => actualOldDiagonalHistory432 steps
local notation "Q" => rawPredictor432 G U a b hδQ
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "η" => actualOldNativeScheduledFiveRate432 J step.J κmin D
local notation "Kf" => actualOldNativeScheduledMfCap432 J step.J κmin D
local notation "Kn" => actualOldNativeScheduledMnCap432 J step.J κmin D
local notation "Ke" => actualOldHistUniformEllCap432 J κmin row
local notation "Kc" => actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D)
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "EF" => actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdfine row) η Ke δ Rf
local notation "EN" => actualOldNativeE1NoiseLocalCap432 step.κ δ K
local notation "EC" => actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdout row) η Kc δ Rc
local notation "E0" => actualOldNativeE1GlobalCap432 step row η Ke δ K
local notation "C0" => actualOldNativeMColCap432 step.L η Kf Kn
local notation "D0" => actualOldNativeMColDiffCap432 step.L Rf Rc η Kf Kn δ
theorem actualOldNativeScheduledRawMismatchFromBall432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀i:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (hδ:0≤δ)(hrf:Rf≤R)(hrc:Rc≤R/step.L)
    (hsmall:25*(K:ℝ)*δ<1)(hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hLK:step.L≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hMember:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (q:CC C)
    (Dball:ℕ)(hBall:3*(R/step.L)+4*(K/step.L)+10≤Dball)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hFine:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) Dball,chord (U e)≤δ)
    (hCopy:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) Dball,chord (Ubar e)≤δ)
    (hHeld:∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) Dball,chord (W e)≤δ):
    |((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q|≤D0*E0+C0*(EF+EN)+EC:=by
  have hRead:=actualOldNativeMismatchReadFromBall432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ
    J steps κmin D v U Ubar W a b R Rf Rc q Dball K hBall hLK hrf hrc hLift hPLen hRLen δ hFine hCopy hHeld
  exact actualOldNativeScheduledRawMismatchContour432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    J steps κmin D v U Ubar W a b hδQ R Rf Rc
    (actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) Dball)
    (actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) Dball) δ K
    hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hδ hrf hrc hsmall hpassF hpassQ hLK
    actualOldNativeRawReverseOrderEquiv432
    (actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U)
    (actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U)
    hPLen hRLen hMember q hRead
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRawMismatchFromBall432
