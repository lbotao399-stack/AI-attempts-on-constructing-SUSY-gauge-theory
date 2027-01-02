import ActualOldNativeScheduledRawMismatchFromBallQSupport432
import ActualOldNativeScheduledCenteredDefectFromWeakBall432
import ActualOldNativeSignedMismatchSupportQLocal432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
open MeasureTheory
noncomputable section
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
set_option maxHeartbeats 1800000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "AA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:PS M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order 0
variable (h:ActualOldNativeAffineChannel432)
set_option quotPrecheck false
theorem actualOldNativeSignedScheduledWeakMismatchDefect432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)(v:ActualPhysicalRowScalars)
    (U:Config N.val)(W:Config M.val)(R:ℕ)
    (a a':PS M.val→AA)(b b':Link M.val→BB)(hδQ:δQ≤1)(g:PS M.val→SU2)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀i:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (q:CC (RegisteredFace M.val))(r Dball K:ℕ)(δ:ℝ)(hδ:0≤δ)
    (hrf:step.L*r≤R)(hrc:r≤R/step.L)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hsmall:25*(K:ℝ)*δ<1)(hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hLK:step.L≤K)(hBall:3*(R/step.L)+4*(K/step.L)+10≤Dball)
    (hLift:∀i:I,(canonicalRoute ((T).lift i)).length≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o ((T).lift j-(T).lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o ((T).lift i)).length≤K)
    (hMember:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,
      (actualOldNativeT0BondDecode432 step.L step.J d).val=(T).member d)
    (g0:PS N.val→SU2)
    (hPhys:∀f∈actualOldFineParentWeakSet432 (N:=N) step.L
      (toNativeSite (actualOldNativeAffineSignedSite432 h q.1.1)) Dball,
        chord (actualOldLocalGaugeField432 g0 U f)≤δ):
    let gf:=fun x:PS N.val=>g (physicalParent (m:=M.val) step.L x)
    let Ug:=actualOldLocalGaugeField432 gf (actualOldNativeAffineSignedField432 U h)
    let Ubg:=actualOldLocalGaugeField432 gf (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h)
    let Wg:=actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432 W h)
    let Qg:=actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432 (rawPredictor432 G U a b hδQ) h)
    let Y:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v Ug Ubg Wg Qg R
    (∀f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) Dball,chord (Ug f)≤δ)→
    (∀f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) Dball,chord (Ubg f)≤δ)→
    (∀f∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) Dball,chord (Wg f)≤δ)→
    let EF:=actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdfine (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D)) (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldHistUniformEllCap432 J κmin (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D)) δ (step.L*r)
    let EN:=actualOldNativeE1NoiseLocalCap432 step.κ δ K
    let EC:=actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdout (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D)) (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D)) δ r
    let E0:=actualOldNativeE1GlobalCap432 step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldHistUniformEllCap432 J κmin (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D)) δ K
    let C0:=actualOldNativeMColCap432 step.L (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldNativeScheduledMfCap432 J step.J κmin D) (actualOldNativeScheduledMnCap432 J step.J κmin D)
    let D0:=actualOldNativeMColDiffCap432 step.L (step.L*r) r (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldNativeScheduledMfCap432 J step.J κmin D) (actualOldNativeScheduledMnCap432 J step.J κmin D) δ
    |((Y).M.transpose *ᵥ eAll (Y).eval) q-(Y).eval.coarse q|≤D0*E0+C0*(EF+EN)+EC ∧
    ∑p:CC (RegisteredFace M.val),|defectMatrix (Y).eval q p|≤
      (actualOldNativeLiftGeom432 (actualOldNativeScheduledFiveRate432 J step.J κmin D))*(actualOldNativeLiftGeom432 ((actualOldNativeScheduledFiveRate432 J step.J κmin D)/2))*(5184*(actualOldNativeScheduledMfCap432 J step.J κmin D)^2+1728*(actualOldNativeScheduledMnCap432 J step.J κmin D)^2+6912*(actualOldNativeScheduledNCap432 J step.J κmin D)^2)*(2/(actualOldNativeScheduledFiveRate432 J step.J κmin D)+2)*δ*step.L+
      (actualOldNativeLiftGeom432 (actualOldNativeScheduledFiveRate432 J step.J κmin D))*(actualOldNativeLiftGeom432 ((actualOldNativeScheduledFiveRate432 J step.J κmin D)/2))*(5184*Real.exp (actualOldNativeScheduledFiveRate432 J step.J κmin D)*(actualOldNativeScheduledMfCap432 J step.J κmin D)^2+1728*(actualOldNativeScheduledMnCap432 J step.J κmin D)^2+6912*(actualOldNativeScheduledNCap432 J step.J κmin D)^2)*Real.exp (-((actualOldNativeScheduledFiveRate432 J step.J κmin D)/2)*(r:ℝ)):=by
  intro gf Ug Ubg Wg Qg Y hFine hCopy hHeld EF EN EC E0 C0 D0
  have hQ:∀p:BC (RegisteredBond M.val),(Y).M (.inr p) q≠0→Qg p.1=rawPredictor432 G Ug a' b' hδQ p.1:=by
    intro p hp
    exact actualOldNativeSignedMismatchSupportQLocal432 (hNM:=hNM) order δF δQ Cn h (actualOldDiagonalHistory432 steps) (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v U W R a a' b b' hδQ g
      hδF hF hOdd q Dball K δ hδ hsmall hpassF hpassQ hLK (by omega)
      hLift hPLen hRLen g0 hPhys p hp
  constructor
  · exact actualOldNativeScheduledRawMismatchFromBallQSupport432 (hNM:=hNM) T
      (fun (_:PS M.val) (x:AA)=>x) (fun (_:Link M.val) (x:BB)=>x.val)
      (fun _=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
      J steps κmin D v Ug Ubg Wg Qg a' b' hδQ R (step.L*r) r δ K
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hδ hrf hrc
      hsmall hpassF hpassQ hLK hPLen hRLen hMember q Dball hBall hLift
      hFine hCopy hHeld hQ
  · exact actualOldNativeScheduledCenteredDefectFromWeakBall432 J steps step κmin D
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hNM
      v Ug Ubg Wg Qg R r Dball hrf hrc q δ hδ (by omega) hCopy hHeld
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedScheduledWeakMismatchDefect432
