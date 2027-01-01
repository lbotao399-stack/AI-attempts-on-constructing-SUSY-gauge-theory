import ActualOldNativeScheduledRawSixCarryLocalGaugesFromBallSupport432
import ActualOldNativeUnaffectedThreeWeakBalls432
import ActualOldNativeRawQLocalUniformThreshold432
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
variable (Dball:ℕ)
local notation "localGauge"=>fun q:C=>actualOldNativeWeakRectangleGauge432 (2*Dball+2) (actualOldNativeWeakBallRoot432 q.1 Dball) W
local notation "gf"=>fun (q:C) (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)=>localGauge q (physicalParent (m:=M.val) step.L x)
local notation "Ug"=>fun q:C=>actualOldLocalGaugeField432 (gf q) U
local notation "Ubg"=>fun q:C=>actualOldLocalGaugeField432 (gf q) Ubar
local notation "Wg"=>fun q:C=>actualOldLocalGaugeField432 (localGauge q) W
local notation "Qg"=>fun q:C=>actualOldLocalGaugeField432 (localGauge q) Q
local notation "Y"=>fun q:C=>registeredOrdinaryInput S step row v (Ug q) (Ubg q) (Wg q) (Qg q) R
theorem actualOldNativeScheduledRawSixCarryUnaffectedUniformRawQ432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀i:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (hδ:0≤δ)(hrf:step.L*r≤R)(hrc:r≤R/step.L)
    (hsmall:25*(K:ℝ)*δ<1)(hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hLK:step.L≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hMember:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hBall:3*(R/step.L)+4*(K/step.L)+10≤Dball)
    (hc:0≤(X).cdc)(ht:0≤(X).tc)(hcb:(X).cdc≤2*(X).bc)
    (weak:Finset C)(ν:C→ℝ)(hν:∀q,0<ν q)
    (hF:δF≤actualOldNativeUniformDeltaF432)
    (ρ A:ℝ)(hA0:0≤A)
    (hK4:4*step.L≤K)
    (hPF:2*(2*step.L+2*K+2)+2<N.val)
    (hPC:2*Dball+2<M.val)
    (hSmall:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1)
    (hPass:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF)
    (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
    (hMask:∀f,actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag f=true→U f=1)
    (hUnaffected:∀q:C,q∈weak→actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q R q.1 ρ A)
    (hf:((Dball+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤ρ)
    (hn:((Dball+6:ℕ):ℝ)≤ρ)
    (hFinal:actualOldNativeOriginalWeakComparisonFinalCap432 step Dball K A≤δ):
    let g:C→ℝ:=fun q=>if q∈weak then 9*gWeak else gRough
    let e:CC C→ℝ:=fun q=>if q.1∈weak then 3*rWeak else rRough
    |(∑q:C,mismatchEnergy (X).eval q)+(∑q:C,defectEnergy (X).eval q)|
      ≤ (∑q:C,(g q+ν q)*coarseBase (X).eval q)+(∑i:CC C,e i^2/ν i.1)/2 := by
  have hballs:∀q:C,q∈weak→
      (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1) Dball,chord (Ug q e)≤δ) ∧
      (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1) Dball,chord (Ubg q e)≤δ) ∧
      (∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1) Dball,chord (Wg q e)≤δ):=by
    intro q hq
    obtain ⟨hU,hUb,hW⟩:=actualOldNativeUnaffectedThreeWeakBalls432 (hNM:=hNM)
      T axialDecode member decode δF δQ Cn U W a b hδQ S row v R tag q.1
      Dball K ρ A hA0 (by omega) hK4 hLift hPLen hRLen hPF hPC hSmall hPass hMask
      (hUnaffected q hq) hf hn
    exact ⟨fun e he=>(hU e he).trans hFinal,fun e he=>(hUb e he).trans hFinal,
      fun e he=>(hW e he).trans hFinal⟩
  have hQLocal:∀q:CC C,q.1∈weak→∀p:BC B,(Y q.1).M (.inr p) q≠0→
      Qg q.1 p.1=rawPredictor432 G (Ug q.1) a b hδQ p.1:=by
    intro q hq p hp
    exact actualOldNativeRawQLocalUniformAtThreshold432 (hNM:=hNM)
      T axialDecode member decode δF δQ Cn (by linarith [mul_nonneg (show 0≤3*(K:ℝ) by positivity) hδ]) hF
      (localGauge q.1) U Ubar W a b hδQ steps row v R q p hp
  exact actualOldNativeScheduledRawSixCarryLocalGaugesFromBallSupport432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn J steps κmin D v U Ubar W a b hδQ R r δ K
    localGauge Dball
    hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hδ hrf hrc
    hsmall hpassF hpassQ hLK hPLen hRLen hMember hLift hBall hc ht hcb weak ν hν hQLocal
    (fun q hq=>(hballs q hq).1) (fun q hq=>(hballs q hq).2.1) (fun q hq=>(hballs q hq).2.2)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRawSixCarryUnaffectedUniformRawQ432
