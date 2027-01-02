import ActualOldNativeSignedScheduledUnaffectedWeakMismatchDefect432
import ActualOldRegisteredGaugeAbsoluteReturnSameScheduled432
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
theorem actualOldNativeSignedScheduledUnaffectedPhysicalMismatchDefect432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)(v:ActualPhysicalRowScalars)
    (U:Config N.val)(W:Config M.val)(R:ℕ)
    (a a':PS M.val→AA)(b b':Link M.val→BB)(hδQ:δQ≤1)
    (q:CC (RegisteredFace M.val))(Dball:ℕ)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀i:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (r K:ℕ)(δ:ℝ)(hδ:0≤δ)
    (hrf:step.L*r≤R)(hrc:r≤R/step.L)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hsmall:25*(K:ℝ)*δ<1)(hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hLK:step.L≤K)(hBall:3*(R/step.L)+4*(K/step.L)+10≤Dball)
    (hLift:∀i:I,(canonicalRoute ((T).lift i)).length≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o ((T).lift j-(T).lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o ((T).lift i)).length≤K)
    (hMember:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,
      (actualOldNativeT0BondDecode432 step.L step.J d).val=(T).member d)
    (ρ A:ℝ)(hA0:0≤A)(hK4:4*step.L≤K)
    (hPF:2*(2*step.L+2*K+2)+2<N.val)(hPC:2*(Dball+1)+2<M.val)
    (hSmall:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1)
    (hPass:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF)
    (tag:PS M.val→FrameOrder)
    (hMask:∀f,actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag f=true→U f=1)
    (hUnaffected:actualOldNativeUnaffectedAnchor432 (actualOldDiagonalHistory432 steps) step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v U
      (centeredReplica (n:=N.val) step.L W) W (rawPredictor432 G U a b hδQ) R (actualOldNativeAffineSignedSite432 h q.1.1) ρ A)
    (hf:((Dball+1+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤ρ)
    (hn:((Dball+1+6:ℕ):ℝ)≤ρ)
    (hFinal:actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball+1) K A≤δ):
    let qphys:=actualOldNativeAffineSignedSite432 h q.1.1
    let g0:=actualOldNativeWeakRectangleGauge432 (2*(Dball+1)+2) (actualOldNativeWeakBallRoot432 qphys (Dball+1)) W
    let g:=g0∘actualOldNativeAffineSignedSite432 h
    let gf:=fun x:PS N.val=>g (physicalParent (m:=M.val) step.L x)
    let Us:=actualOldNativeAffineSignedField432 U h
    let Ub:=actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h
    let Ws:=actualOldNativeAffineSignedField432 W h
    let Qs:=actualOldNativeAffineSignedField432 (rawPredictor432 G U a b hδQ) h
    let Y:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v (actualOldLocalGaugeField432 gf Us)
      (actualOldLocalGaugeField432 gf Ub) (actualOldLocalGaugeField432 g Ws) (actualOldLocalGaugeField432 g Qs) R
    let X:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v Us Ub Ws Qs R
    let EF:=actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdfine (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D)) (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldHistUniformEllCap432 J κmin (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D)) δ (step.L*r)
    let EN:=actualOldNativeE1NoiseLocalCap432 step.κ δ K
    let EC:=actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdout (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D)) (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D)) δ r
    let E0:=actualOldNativeE1GlobalCap432 step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldHistUniformEllCap432 J κmin (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D)) δ K
    let C0:=actualOldNativeMColCap432 step.L (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldNativeScheduledMfCap432 J step.J κmin D) (actualOldNativeScheduledMnCap432 J step.J κmin D)
    let D0:=actualOldNativeMColDiffCap432 step.L (step.L*r) r (actualOldNativeScheduledFiveRate432 J step.J κmin D) (actualOldNativeScheduledMfCap432 J step.J κmin D) (actualOldNativeScheduledMnCap432 J step.J κmin D) δ
    |((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q|≤3*(D0*E0+C0*(EF+EN)+EC) ∧
    ∑p:CC (RegisteredFace M.val),|defectMatrix (X).eval q p|≤
      9*((actualOldNativeLiftGeom432 (actualOldNativeScheduledFiveRate432 J step.J κmin D))*(actualOldNativeLiftGeom432 ((actualOldNativeScheduledFiveRate432 J step.J κmin D)/2))*(5184*(actualOldNativeScheduledMfCap432 J step.J κmin D)^2+1728*(actualOldNativeScheduledMnCap432 J step.J κmin D)^2+6912*(actualOldNativeScheduledNCap432 J step.J κmin D)^2)*(2/(actualOldNativeScheduledFiveRate432 J step.J κmin D)+2)*δ*step.L+
      (actualOldNativeLiftGeom432 (actualOldNativeScheduledFiveRate432 J step.J κmin D))*(actualOldNativeLiftGeom432 ((actualOldNativeScheduledFiveRate432 J step.J κmin D)/2))*(5184*Real.exp (actualOldNativeScheduledFiveRate432 J step.J κmin D)*(actualOldNativeScheduledMfCap432 J step.J κmin D)^2+1728*(actualOldNativeScheduledMnCap432 J step.J κmin D)^2+6912*(actualOldNativeScheduledNCap432 J step.J κmin D)^2)*Real.exp (-((actualOldNativeScheduledFiveRate432 J step.J κmin D)/2)*(r:ℝ))):=by
  intro qphys g0 g gf Us Ub Ws Qs Y X EF EN EC E0 C0 D0
  let E:=D0*E0+C0*(EF+EN)+EC
  let Gc:=(actualOldNativeLiftGeom432 (actualOldNativeScheduledFiveRate432 J step.J κmin D))*(actualOldNativeLiftGeom432 ((actualOldNativeScheduledFiveRate432 J step.J κmin D)/2))*(5184*(actualOldNativeScheduledMfCap432 J step.J κmin D)^2+1728*(actualOldNativeScheduledMnCap432 J step.J κmin D)^2+6912*(actualOldNativeScheduledNCap432 J step.J κmin D)^2)*(2/(actualOldNativeScheduledFiveRate432 J step.J κmin D)+2)*δ*step.L+
      (actualOldNativeLiftGeom432 (actualOldNativeScheduledFiveRate432 J step.J κmin D))*(actualOldNativeLiftGeom432 ((actualOldNativeScheduledFiveRate432 J step.J κmin D)/2))*(5184*Real.exp (actualOldNativeScheduledFiveRate432 J step.J κmin D)*(actualOldNativeScheduledMfCap432 J step.J κmin D)^2+1728*(actualOldNativeScheduledMnCap432 J step.J κmin D)^2+6912*(actualOldNativeScheduledNCap432 J step.J κmin D)^2)*Real.exp (-((actualOldNativeScheduledFiveRate432 J step.J κmin D)/2)*(r:ℝ))
  have hAll:∀a0:Fin 3,
      |((Y).M.transpose *ᵥ eAll (Y).eval) (q.1,q.2.1,a0)-(Y).eval.coarse (q.1,q.2.1,a0)|≤E∧
      ∑p:CC (RegisteredFace M.val),|defectMatrix (Y).eval (q.1,q.2.1,a0) p|≤Gc:=by
    intro a0
    exact actualOldNativeSignedScheduledUnaffectedWeakMismatchDefect432 (hNM:=hNM) order δF δQ Cn h J steps κmin D v U W R
      a a' b b' hδQ (q.1,q.2.1,a0) Dball hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock r K δ hδ
      hrf hrc hδF hF hsmall hpassF hpassQ hLK hBall hLift hPLen hRLen hMember
      ρ A hA0 hK4 hPF hPC hSmall hPass tag hMask hUnaffected hf hn hFinal
  have hE:0≤E:=(abs_nonneg _).trans (hAll 0).1
  have hG:0≤Gc:=(Finset.sum_nonneg (fun _ _=>abs_nonneg _)).trans (hAll 0).2
  exact ⟨actualOldRegisteredMismatchGaugeReturn432 (N:=N) (M:=M) steps step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) hNM v Us Ub Ws Qs R g
      q.1 q.2.1 E hE (fun a0=>(hAll a0).1) q.2.2,
    actualOldRegisteredDefectGaugeReturn432 (N:=N) (M:=M) steps step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) hNM v Us Ub Ws Qs R g
      q.1 q.2.1 Gc hG (fun a0=>(hAll a0).2) q.2.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedScheduledUnaffectedPhysicalMismatchDefect432
