import ActualOldNativeSignedScheduledUnaffectedPhysicalMismatchDefect432
import ActualOldNativeAllChannelHeldEnergyBank432
import ActualOldNativeHeldTreeOneUnified432
import ActualOldNativeAllChannelLiteralT0RawLaw432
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
open MeasureTheory XuGap.Sprint19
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
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "Ts"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "ax"=>fun (_:PS M.val) (x:AA)=>x
local notation "mem"=>fun (_:Link M.val) (x:BB)=>x.val
local notation "dec"=>fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J
local notation "G0"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (Ts idH) ax mem dec δF δQ Cn

/- Exact same original owner identity-channel raw predictor, not
an independently fitted T0 field. Raw geometry equality is genuine,
and predictor proof argument is transported by equality elimination. -/
theorem actualOldNativeLiteralT0OwnerRawPredictorEq432(U:Config N.val)
    (a:PS M.val→AA)(b:Link M.val→BB)(hδQ:δQ≤1):
    rawPredictor432 G0 U a b hδQ=rawPredictor432 G U a b hδQ:=by
  have hG0:G0=G:=actualOldNativeAllChannelLiteralT0RawLaw432 (hNM:=hNM) order idH δF δQ Cn
  have hPred (A B : RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=I) (Order:=FrameOrder)
      (TagA:=AA) (TagB:=BB) (Box:=Fin 4→Fin step.L)
      (Edge:=ActualOldRawPatchEdge432 (T).lift) (Face:=ActualOldRawPatchFace432 (T).lift) step.J)
      (he:A=B) (hA:A.δQ≤1) (hB:B.δQ≤1) :
      rawPredictor432 A U a b hA=rawPredictor432 B U a b hB:=by
    subst B
    rfl
  exact hPred G0 G hG0 hδQ hδQ

/- Actual canonical held field on the same original owner chart, with
literal T0 all-channel registration. The exact caller may instantiate
A0 with the original selected rows (including actual frozen values);
tree-one follows for that same held field without a new hMask.
The actual row result is the old original moving Xh eval, not a
separate recomputed signed predictor. -/
theorem actualOldNativeOwnerLiteralT0HeldWeakMismatchDefect432
    {Seed RowTy:Type}[Fintype Seed][Fintype RowTy]
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)(v:ActualPhysicalRowScalars)
    (W:Config M.val)(R:ℕ)(a:PS M.val→AA)(b:Link M.val→BB)(hδQ:δQ≤1)
    (tag:PS M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(rOwner:ℝ)
    (A0:XuGap.Sprint19.Rows (Link N.val×Fin 3) RowTy)(UF:Config N.val)(g:ℝ)
    (z:ActualOldOrdinaryActiveCol432 N M step.L sites rOwner
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)(hPeriod:1<M.val)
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
    (ρ A:ℝ)(hA0:0≤A)(hK4:4*step.L≤K)
    (hPF:2*(2*step.L+2*K+2)+2<N.val)(hPC:2*(Dball+1)+2<M.val)
    (hSmall:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1)
    (hPass:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF)
    (hf:((Dball+1+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤ρ)
    (hn:((Dball+1+6:ℕ):ℝ)≤ρ)
    (hFinal:actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball+1) K A≤δ):
    let U:=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites rOwner A0 W UF g z
    let Q:=rawPredictor432 G0 U a b hδQ
    let X:=actualOldNativeAllChannelMovingInput432 (hNM:=hNM) Ts W ax mem dec
      δF δQ Cn a b hδQ steps (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v R U h
    actualOldNativeUnaffectedAnchor432 (actualOldDiagonalHistory432 steps) step
      (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v U
      (centeredReplica (n:=N.val) step.L W) W Q R (actualOldNativeAffineSignedSite432 h q.1.1) ρ A →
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
  intro U Q X hUnaffected EF EN EC E0 C0 D0
  have hQ:Q=rawPredictor432 G U a b hδQ:=
    actualOldNativeLiteralT0OwnerRawPredictorEq432 (hNM:=hNM) order δF δQ Cn U a b hδQ
  have hUnaffected':actualOldNativeUnaffectedAnchor432 (actualOldDiagonalHistory432 steps) step
      (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v U
      (centeredReplica (n:=N.val) step.L W) W (rawPredictor432 G U a b hδQ) R (actualOldNativeAffineSignedSite432 h q.1.1) ρ A:=by
    rw [←hQ]
    exact hUnaffected
  have hMask:∀f,actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag f=true→U f=1:=
    actualOldNativeCanonicalHeldRawTreeOne432 N M step hNM tag sites rOwner A0 W UF g z hPeriod
  have hMem:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,
      (actualOldNativeT0BondDecode432 step.L step.J d).val=(T).member d:=fun _ _=>rfl
  have hRes:=actualOldNativeSignedScheduledUnaffectedPhysicalMismatchDefect432 (hNM:=hNM) order δF δQ Cn h
    J steps κmin D v U W R a a b b hδQ q Dball hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock
    r K δ hδ hrf hrc hδF hF hsmall hpassF hpassQ hLK hBall hLift hPLen hRLen hMem
    ρ A hA0 hK4 hPF hPC hSmall hPass tag hMask hUnaffected' hf hn hFinal
  have hX:X=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step
      (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v
      (actualOldNativeAffineSignedField432 U h)
      (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h)
      (actualOldNativeAffineSignedField432 W h)
      (actualOldNativeAffineSignedField432 (rawPredictor432 G U a b hδQ) h) R:=by
    change registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step
      (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D) v
      (actualOldNativeAffineSignedField432 U h)
      (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h)
      (actualOldNativeAffineSignedField432 W h)
      (actualOldNativeAffineSignedField432 Q h) R=_
    rw [hQ]
  rw [hX]
  exact hRes
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0OwnerRawPredictorEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLiteralT0HeldWeakMismatchDefect432
