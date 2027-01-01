import ActualOldNativeNOutgoingSymmetry432
import ActualOldNativeScheduledPhysicalMeshGram432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators Matrix.Norms.Elementwise
theorem actualOldNativeScheduledNFromRootCell432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D v A:ℝ)(hv:0<v)(hA0:0≤A)
    (hRootDiff:let S:=actualOldDiagonalHistory432 steps
      let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
      ∀p∈actualHistoryComplexBox432 v,∀i j,DifferentiableAt ℂ
        (fun q=>actualOrdinaryC3root S step row q i j) p)
    (hRootCap:let S:=actualOldDiagonalHistory432 steps
      let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
      ∀p∈actualHistoryComplexBox432 v,∀i j,‖actualOrdinaryC3root S step row p i j‖≤A)
    (hRootSeam:let S:=actualOldDiagonalHistory432 steps
      let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
      ∀p i,p∈actualHistoryComplexBox432 v→actualHistoryMomentumTranslate432 p (Pi.single i 1)∈actualHistoryComplexBox432 v→
        actualOrdinaryC3root S step row (actualHistoryMomentumTranslate432 p (Pi.single i 1))=
          actualOrdinaryC3root S step row p)
    (hRootReal:let S:=actualOldDiagonalHistory432 steps
      let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
      ∀p,(∀i,(p i).im=0∧|(p i).re|≤Real.pi)→
        actualOrdinaryC3root S step row (-p)=(actualOrdinaryC3root S step row p).map star):
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryN (actualOldDiagonalHistory432 steps) step
        (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D))):=by
  let K:=step.J
  let σ:=actualOldNativeC3StageSigma432 J κmin D
  let σ':=actualOldNativeC3StageSigma432 K κmin D
  let γ:=actualOldNativeC3ScheduledGamma432 J K κmin D
  let B:=actualOldNativeC3ScheduledRootBounds432 J K κmin D
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let w0:=actualOldNativeMnUniformWidth432 J K κmin σ' γ B
  let w:=min w0 v
  let JJ:=actualOldNativeNOutgoingJCap432 K κmin σ' γ B
  let HI:=actualOldHistUniformModifiedInvEntryConst432 K κmin σ'
  let E:=actualOldHistUniformDEntry432
  let C:=1+36*JJ^2*HI+144*A*E*HI*JJ
  have hσ':0≤σ':=(actualOldNativeC3StageSigmaPositive432 K κmin D).le
  have hw0:0<w0:=actualOldNativeMnUniformWidthPositive432 J K (by dsimp [K];omega) κmin σ' γ hmin hσ' B
  have hw:0<w:=lt_min hw0 hv
  have hwv:w≤v:=min_le_right _ _
  have hww0:w≤w0:=min_le_left _ _
  have hJJ:0≤JJ:=le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hHI:0≤HI:=(actualOldHistUniformModifiedInvEntryConstPositive432 K κmin σ' hmin hσ').le
  have hE:0≤E:=by unfold E actualOldHistUniformDEntry432;positivity
  have hC:0≤C:=by dsimp [C];positivity
  have hO (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):=
    actualOldNativeNOutgoingUniform432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ hmin hκ hκs hσ' B
      p (actualOldNativeThinBoxMono432 w _ hww0 p hp)
  apply actualOldFourierReceiptFromUniformBox432 _ w C hw hC
  · intro i j p hp
    have hn:(-p)∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
    exact (actualOldNativeNProductDifferentiable432 S step row p (hO p hp).1 (hO (-p) hn).1
      (hO p hp).2.2.1 (hRootDiff p (actualOldNativeThinBoxMono432 w _ hwv p hp)) i j).differentiableWithinAt
  · intro a b p i hp hq
    have hOutgoing:=actualOldNativeNOutgoingSeam432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ hmin hκ hκs B p i
      (actualOldNativeThinBoxMono432 w _ hww0 p hp) (actualOldNativeThinBoxMono432 w _ hww0 _ hq)
    exact congrArg (fun M:Matrix HistComplement HistDoubledTwo ℂ=>M a b)
      (actualOldNativeNProductSeam432 S step row p i hOutgoing.1 hOutgoing.2.1 hOutgoing.2.2
        (hRootSeam p i (actualOldNativeThinBoxMono432 w _ hwv p hp) (actualOldNativeThinBoxMono432 w _ hwv _ hq)))
  · intro p hp i j
    have hn:(-p)∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
    exact actualOldNativeNProductEntry432 S step row p JJ HI E A hJJ hHI hE hA0
      (hO p hp).2.1 (hO (-p) hn).2.1 (hO p hp).2.2.2.1 (hO p hp).2.2.2.2
      (hRootCap p (actualOldNativeThinBoxMono432 w _ hwv p hp)) i j
  · intro p hp i j
    have hOutgoing:=actualOldNativeNOutgoingReality432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ hmin hκ hκs hσ' B p hp
    exact congrArg (fun M:Matrix HistComplement HistDoubledTwo ℂ=>M i j)
      (actualOldNativeNProductReality432 S step row p (fun i=>(hp i).1) hOutgoing.1 hOutgoing.2 (hRootReal p hp))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledNFromRootCell432
