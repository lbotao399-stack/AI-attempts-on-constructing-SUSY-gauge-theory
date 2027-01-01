import ActualOldNativeScheduledRoughMismatch432
import ActualOldNativeScheduledRegisteredStrongDefect432
import ActualOldNativeRegisteredLocalGaugeCarryDirect432
import ActualOldNativeScheduledRawMismatchFromBallQSupport432
import ActualOldNativeScheduledCenteredDefectFromWeakBall432
import ActualOldNativeScheduledRawMismatchFromBall432
noncomputable section
set_option maxHeartbeats 4000000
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
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I) (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W:Config M.val)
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
variable (localGauge:RegisteredFace M.val→XuGap.ActualFiniteSU2OverlapU01.Site M.val→SU2)
variable (Dball:ℕ)
local notation "gf"=>fun (q:RegisteredFace M.val) (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)=>localGauge q (XuGap.ActualReplicaPlaquette851.physicalParent (m:=M.val) step.L x)
local notation "Ug"=>fun q:RegisteredFace M.val=>actualOldLocalGaugeField432 (gf q) U
local notation "Ubg"=>fun q:RegisteredFace M.val=>actualOldLocalGaugeField432 (gf q) Ubar
local notation "Wg"=>fun q:RegisteredFace M.val=>actualOldLocalGaugeField432 (localGauge q) W
local notation "Qg"=>fun q:RegisteredFace M.val=>actualOldLocalGaugeField432 (localGauge q) Q
local notation "Y" => fun q:RegisteredFace M.val=>registeredOrdinaryInput S step row v (Ug q) (Ubg q) (Wg q) (Qg q) R
/-! Each selected anchor has its actual local common proof gauge and a true common stored-link ball; the
true transformed original Q needs to agree with the raw re-evaluation only on actual nonzero noise support (hQLocal).
No global union of weak fields is used. The exact full color return
bounds pay 9 and 3, with all-q rough prices still supplied internally. -/
theorem actualOldNativeScheduledRawSixCarryLocalGaugesFromBallSupport432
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
    (hQLocal:∀q:CC C,q.1∈weak→∀p:BC B,(Y q.1).M (.inr p) q≠0→
      Qg q.1 p.1=rawPredictor432 G (Ug q.1) a b hδQ p.1)
    (hFine:∀q:C,q∈weak→∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1) Dball,chord (Ug q e)≤δ)
    (hCopy:∀q:C,q∈weak→∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1) Dball,chord (Ubg q e)≤δ)
    (hHeld:∀q:C,q∈weak→∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1) Dball,chord (Wg q e)≤δ):
    let g:C→ℝ:=fun q=>if q∈weak then 9*gWeak else gRough
    let e:CC C→ℝ:=fun q=>if q.1∈weak then 3*rWeak else rRough
    |(∑q:C,mismatchEnergy (X).eval q)+(∑q:C,defectEnergy (X).eval q)|
      ≤ (∑q:C,(g q+ν q)*coarseBase (X).eval q)+(∑i:CC C,e i^2/ν i.1)/2 := by
  dsimp only
  have A:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  have hGpos:0≤gWeak:=by
    have hη:=A.ηpos
    unfold actualOldNativeLiftGeom432
    positivity
  have hRoughPos:0≤gRough:=by positivity
  have hG:∀p:C,p∈weak→∀k:Fin 2,∀a0:Fin 3,
      (∑j:CC C,|defectMatrix (Y p).eval (p,k,a0) j|)≤gWeak := by
    intro p hp k a0
    exact actualOldNativeScheduledCenteredDefectFromWeakBall432 J steps step κmin D
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hNM
      v (Ug p) (Ubg p) (Wg p) (Qg p) R r Dball hrf hrc (p,k,a0) δ hδ (by omega) (hCopy p hp) (hHeld p hp)
  have hR:∀p:C,p∈weak→∀k:Fin 2,∀a0:Fin 3,
      |((Y p).M.transpose *ᵥ eAll (Y p).eval) (p,k,a0)-(Y p).eval.coarse (p,k,a0)|≤rWeak := by
    intro p hp k a0
    exact actualOldNativeScheduledRawMismatchFromBallQSupport432 (hNM:=hNM)
      T axialDecode member decode δF δQ Cn J steps κmin D v
      (Ug p) (Ubg p) (Wg p) (Qg p) a b hδQ R (step.L*r) r δ K
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hδ hrf hrc
      hsmall hpassF hpassQ hLK hPLen hRLen hMember (p,k,a0) Dball hBall hLift
      (hFine p hp) (hCopy p hp) (hHeld p hp) (hQLocal (p,k,a0) hp)
  have hGR:∀q:CC C,q.1∉weak→(∑j:CC C,|defectMatrix (X).eval q j|)≤gRough := by
    intro q hq
    exact actualOldNativeScheduledRegisteredStrongDefect432 (N:=N) (M:=M) J steps step κmin D
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hNM
      v U Ubar W Q R q
  have hRR:∀q:CC C,q.1∉weak→|((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q|≤rRough := by
    intro q hq
    exact actualOldNativeScheduledRoughMismatch432 (N:=N) (M:=M) J steps step κmin D
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hNM
      v U Ubar W Q R q
  exact actualOldNativeRegisteredLocalGaugeCarryDirect432 (N:=N) (M:=M) steps step row hNM v U Ubar W Q R
    localGauge hc ht hcb weak (fun _=>gWeak) (fun _=>gRough) ν (fun _ _=>rWeak) (fun _=>rRough)
    (fun _=>hGpos) (fun _=>hRoughPos) hν hG hR hGR hRR

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRawSixCarryLocalGaugesFromBallSupport432
