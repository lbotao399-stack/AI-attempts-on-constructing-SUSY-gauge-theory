import ActualOldNativeRegisteredMColumnCaps432
import ActualOldNativeRegisteredE1GlobalContour432
import ActualOldNativeScheduledFiveContourRates432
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
open scoped Matrix BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I) (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
def actualOldNativeE1FineLocalCap432(cdf η Ke δ:ℝ)(r:ℕ):ℝ:=
  Real.sqrt cdf*(8*δ^2)+actualOldNativeFineEllCap432 η Ke*(8*δ^2)+
    (3*(Fintype.card HistTwo:ℝ)*actualOldWeakSameCap432 η Ke δ r)*(4*δ)
def actualOldNativeE1NoiseLocalCap432(κ δ:ℝ)(K:ℕ):ℝ:=
  Real.sqrt κ*((875*(K:ℝ)^2+38*K)*δ^2)
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W:Config M.val)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (R Rf Rc:ℕ)(Fweak:Finset (Link N.val))(Cweak:Finset (Link M.val))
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
/-- Complete actual local stored read requirements for one physical selected
column. Raw and held support distinct from the actual copied Ubar column.
No numerical row cap or independent fitted Q in the record. -/
structure ActualOldNativeMismatchReadReceipts432(q:CC C):Prop where
  rawWeak:∀e∈Fweak,chord (U e)≤δ
  heldWeak:∀e∈Cweak,chord (W e)≤δ
  mixedCol:actualOldPhysicalMixedColWeak432 step Ubar Rf δ q.1.1
  heldCol:actualOldPhysicalSameColWeak432 W Rc δ q.1.1
  fineOwn:∀f:FC F,(X).M (.inl f) q≠0→∀e∈actualRouteReads f.1.1
    (physicalPlaquetteRoute (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1)),e∈Fweak
  finePath:∀f:FC F,(X).M (.inl f) q≠0→∀z:LiftVector,(canonicalRoute z).length≤Rf→
    ∀e∈actualRouteReads f.1.1 (canonicalRoute z),e∈Fweak
  fineSecondary:∀f:FC F,(X).M (.inl f) q≠0→∀p:F×Fin 3,(X).ell (f.1,f.2.2) p≠0→
    ∀e∈actualRouteReads p.1.1 (physicalPlaquetteRoute (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)),e∈Fweak
  coarseOwn:∀e∈actualRouteReads q.1.1
    (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈Cweak
  coarsePath:∀z:LiftVector,(canonicalRoute z).length≤Rc→∀e∈actualRouteReads q.1.1 (canonicalRoute z),e∈Cweak
  coarseSecondary:∀p:C×Fin 3,(X).ellc (q.1,q.2.2) p≠0→∀e∈actualRouteReads p.1.1
    (physicalPlaquetteRoute (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)),e∈Cweak
  noisePair:∀p:BC B,(X).M (.inr p) q≠0→
    ∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (Site M.val)),∀i j o,∀e∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),e∈Fweak
  noiseRoot:∀p:BC B,(X).M (.inr p) q≠0→
    ∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (Site M.val)),∀i o,∀e∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),e∈Fweak
  noiseLine:∀p:BC B,(X).M (.inr p) q≠0→∀j:TagB,∀e∈actualRouteReads
      ((G).site p.1.1 ((G).sampleLeft p.1 j)) (List.replicate step.L (.inl p.1.2)),e∈Fweak
  noiseHeld:∀p:BC B,(X).M (.inr p) q≠0→p.1∈Cweak

theorem actualOldNativeScheduledRawMismatchContour432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀i:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (hδ:0≤δ)(hrf:Rf≤R)(hrc:Rc≤R/step.L)
    (hsmall:25*(K:ℝ)*δ<1)(hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hLK:step.L≤K)(rev:FrameOrder≃FrameOrder)
    (hrev:∀y:Site M.val,∀i j o,rawPair432 G U y j i (rev o)=(rawPair432 G U y i j o)⁻¹)
    (hself:∀y:Site M.val,∀i o,rawPair432 G U y i i o=1)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hMember:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (q:CC C)
    (hRead:ActualOldNativeMismatchReadReceipts432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      J steps κmin D v U Ubar W a b hδQ R Rf Rc Fweak Cweak δ q):
    |((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q|≤D0*E0+C0*(EF+EN)+EC:=by
  have A:ActualOldFourierContourRateReceipts432 S step row η Kf Kn (actualOldNativeScheduledNCap432 J step.J κmin D) Ke Kc:=
    actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  have hmF:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤Kf/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)):=A.mf
  have hmN:∀z a b,|actualPhysicalFourierCoefficient (restrictActualRealMomentum (actualOrdinaryMn S step row)) z a b|≤Kn*Real.exp (-η*((canonicalRoute z).length:ℝ)):=A.mn
  have hCol:=actualOldNativeRegisteredMColumnCaps432 steps step row v U Ubar W Q R Rf Rc η Kf Kn δ A.ηpos A.fineNonneg A.noiseNonneg hmF hmN hNM hrf hrc hδ q hRead.mixedCol hRead.heldCol
  have hE:0≤E0:=by
    unfold actualOldNativeE1GlobalCap432 actualOldNativeFineEllCap432
    have hKe:=A.ellFineNonneg
    have hG:0≤actualOldNativeLiftGeom432 η:=by unfold actualOldNativeLiftGeom432;positivity
    positivity
  have hEF:0≤EF:=by
    unfold actualOldNativeE1FineLocalCap432 actualOldNativeFineEllCap432 actualOldWeakSameCap432
    have hKe:=A.ellFineNonneg
    have hη:=A.ηpos
    have hG:0≤actualOldNativeLiftGeom432 η:=by unfold actualOldNativeLiftGeom432;positivity
    have hG':0≤actualOldNativeLiftGeom432 (η/2):=by unfold actualOldNativeLiftGeom432;positivity
    positivity
  have hEN:0≤EN:=by unfold actualOldNativeE1NoiseLocalCap432;positivity
  apply actualOldNativeScheduledRegisteredMismatchCore432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hNM T
    (actualOldNativeSineZeroField432 U Fweak) (actualOldNativeSineZeroField432 W Cweak)
    v U Ubar W Q R q C0 D0 E0 (EF+EN) EC hE (add_nonneg hEF hEN)
  · exact hCol.1
  · exact hCol.2
  · intro p
    exact actualOldNativeRegisteredE1GlobalContour432 steps step row U W hNM T Fweak Cweak δ η Ke
      hδ A.ηpos A.ellFineNonneg hRead.rawWeak hRead.heldWeak K hLK hPLen A.ellFine p
  · intro p hp
    cases p with
    | inl f=>
      have hh:=actualOldNativeRegisteredFineSineContourLocal432 steps step row v U Ubar W Q R Fweak
        η Ke δ A.ηpos A.ellFineNonneg hδ Rf hrf A.ellFine f hRead.rawWeak
        (hRead.fineOwn f hp) (hRead.finePath f hp) (hRead.fineSecondary f hp)
      exact hh.trans (by change EF≤EF+EN; linarith)
    | inr p=>
      have hh:=actualOldNativeRegisteredNoiseSineLocal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
        U W Fweak Cweak steps row v Ubar R a b hδQ p.1 p.2 K δ hδ hsmall hpassF hpassQ hLK rev
        (fun y _=>hrev y) (fun y _=>hself y) (fun _ _=>hPLen) (fun _ _=>hRLen)
        hRead.rawWeak hRead.heldWeak (hRead.noisePair p hp) (hRead.noiseRoot p hp) (hRead.noiseLine p hp)
        (hRead.noiseHeld p hp) (hMember p.1)
      exact hh.trans (by change EN≤EF+EN; linarith)
  · exact actualOldNativeRegisteredCoarseSineContourLocal432 steps step row v U Ubar W Q R Cweak
      η Kc δ A.ηpos A.ellCoarseNonneg hδ Rc hrc A.ellCoarse q hRead.heldWeak hRead.coarseOwn
      hRead.coarsePath hRead.coarseSecondary
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRawMismatchContour432
