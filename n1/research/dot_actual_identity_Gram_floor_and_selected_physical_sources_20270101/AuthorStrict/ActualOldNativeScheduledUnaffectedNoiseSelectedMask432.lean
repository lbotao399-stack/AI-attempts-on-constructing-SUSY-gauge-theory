import ActualOldNativeMismatchNoiseSelectedMaskFromBall432
import ActualOldNativeScheduledRawSixCarryUnaffectedUniformRawQ432
import ActualOldNativeFinalMacroThreshold432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators
open MeasureTheory
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I) (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)
variable (v:ActualPhysicalRowScalars)(U:Config N.val)(W:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L W
variable (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (R r:ℕ)
variable (Dball K:ℕ)(ρ A:ℝ)
local notation "δ" => actualOldNativeOriginalWeakComparisonFinalCap432 step Dball K A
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
local notation "EF" => actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdfine row) η Ke δ (step.L*r)
local notation "EN" => actualOldNativeE1NoiseLocalCap432 step.κ δ K
local notation "EC" => actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdout row) η Kc δ r
local notation "E0" => actualOldNativeE1GlobalCap432 step row η Ke δ K
local notation "C0" => actualOldNativeMColCap432 step.L η Kf Kn
local notation "D0" => actualOldNativeMColDiffCap432 step.L (step.L*r) r η Kf Kn δ
local notation "Kcomp" => actualOldNativeScheduledNCap432 J step.J κmin D
local notation "Geom" => actualOldNativeLiftGeom432 η
local notation "HalfGeom" => actualOldNativeLiftGeom432 (η/2)
local notation "gWeak" => Geom*HalfGeom*(5184*Kf^2+1728*Kn^2+6912*Kcomp^2)*(2/η+2)*δ*step.L
  +Geom*HalfGeom*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Kcomp^2)*Real.exp (-(η/2)*(r:ℝ))
local notation "rWeak" => D0*E0+C0*(EF+EN)+EC

local notation "gRough" => 1+Geom^2*(1296*Kf^2+432*Kn^2+1728*Kcomp^2)
local notation "rRough" => actualOldNativeRegisteredRoughMismatchCap432 step row η Kf Kn Ke Kc
local notation "localGauge"=>fun q:C=>actualOldNativeWeakRectangleGauge432 (2*Dball+2) (actualOldNativeWeakBallRoot432 q.1 Dball) W
local notation "gf"=>fun (q:C) (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)=>localGauge q (physicalParent (m:=M.val) step.L x)
local notation "Ug"=>fun q:C=>actualOldLocalGaugeField432 (gf q) U
local notation "Ubg"=>fun q:C=>actualOldLocalGaugeField432 (gf q) Ubar
local notation "Wg"=>fun q:C=>actualOldLocalGaugeField432 (localGauge q) W
local notation "Qg"=>fun q:C=>actualOldLocalGaugeField432 (localGauge q) Q
local notation "Y"=>fun q:C=>registeredOrdinaryInput S step row v (Ug q) (Ubg q) (Wg q) (Qg q) R

/-- On the original unaffected weak anchor, the exact actual macro
admission discharges the historical selected physical DQ success mask
at every nonzero original M noise coefficient. Same Q,U,W; no new
weak gauge or mask premise. -/
theorem actualOldNativeScheduledUnaffectedNoiseSelectedMask432
    (hL2:2≤step.L)(hLK:step.L≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hBall:3*(R/step.L)+4*(K/step.L)+10≤Dball)
    (hF:0<δF)(hFuniform:δF≤actualOldNativeUniformDeltaF432)(hQ:0<δQ)(hA0:0≤A)
    (hMacro:((Dball:ℝ)+1)*A < Classical.choose (actualOldNativeFinalMacroThreshold432 step K δF δQ
      1 hF hQ (by norm_num)))
    (hK4:4*step.L≤K)
    (hPF:2*(2*step.L+2*K+2)+2<N.val)
    (hPC:2*Dball+2<M.val)
    (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
    (hMask:∀f,actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag f=true→U f=1)
    (q:CC C)(hUnaffected:actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q R q.1.1 ρ A)
    (hf:((Dball+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤ρ)
    (hn:((Dball+6:ℕ):ℝ)≤ρ)
    (p:BC B)(hp:(X).M (.inr p) q≠0):
    rawSiteOK432 G U p.1.1∧rawSiteOK432 G U (advance p.1.1 p.1.2)∧rawBondOK432 G U a p.1:=by
  have hv:0<(1:ℝ):=by norm_num
  have hs:=(Classical.choose_spec (actualOldNativeFinalMacroThreshold432 step K δF δQ
    1 hF hQ hv)).2 Dball A hA0 hMacro
  obtain ⟨hδ,hSmall,hPass,hsmall,hpassF,hpassQ,_,hEps⟩:=hs
  obtain ⟨hU,hUb,hW⟩:=actualOldNativeUnaffectedThreeWeakBalls432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn U W a b hδQ S row v R tag q.1.1
    Dball K ρ A hA0 hL2 hK4 hLift hPLen hRLen hPF hPC hSmall hPass hMask
    hUnaffected hf hn
  exact actualOldNativeMismatchNoiseSelectedMaskFromBall432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn hδQ steps row v U Ubar W a b R
    q Dball K hBall hLK hLift hPLen hRLen p hp (gf q.1) δ
    hδ hsmall hpassF hpassQ hF.le hFuniform hU
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledUnaffectedNoiseSelectedMask432
