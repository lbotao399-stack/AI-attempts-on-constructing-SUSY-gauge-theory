import ActualFlagshipBareFullPhysicalStationaryPair432
import ActualFlagshipBareJointPhysicalPairMatrix432

/-! Actual original ordinary-only physical uncut P2 stationarity
at the literal free A0B and centered frame χ=0. All arbitrary
real physical tests; actual positive-column normal equation
follows by Author exact same-row unit-column assembly. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipBareStationaryTangent432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (B:FirstStationaryPotential M):ActualJointTangent432 N M→ℝ:=
  Sum.elim (actualFlagshipBareA0432 steps step B) (fun _=>0)

theorem actualFlagshipBareStationaryAllRealTests432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ':0<step.J)(hκ':0<step.κ)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (B:FirstStationaryPotential M)(W:ActualJointTangent432 N M→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualFlagshipBareJointRowPairWithB432 steps step row data cutF read W
      (actualFlagshipBareStationaryTangent432 steps step B) B=0:=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hOdd:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hAbs:=actualFlagshipBareA0CoverAbsFromHistory432 (N:=N) steps step hL hOdd hκ0
    hL' hOdd' hJ' hκ'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,actualFlagshipBareJointPhysicalPairRealRead432 steps step row hκ'.le
    hNM cutC cutF lift r0 σ hcover read W (actualFlagshipBareStationaryTangent432 steps step B) B]
  have he:(fun e=>(actualFlagshipBareStationaryTangent432 steps step B (.inl e):ℂ))=
      actualFlagshipBareComplexA0432 steps step (fun e=>(B e:ℂ)):=by
    funext e
    exact (actualFlagshipBareA0RealComplexRead432 steps step hAbs B e).symm
  have hzero:(fun e=>(actualFlagshipBareStationaryTangent432 steps step B (.inr e):ℂ))=0:=by
    funext e
    simp [actualFlagshipBareStationaryTangent432]
  rw [he,hzero]
  exact actualFlagshipBareFullPhysicalStationaryPair432 J steps hA hJ κmin hmin hκ row hRow
    step hNM hL' hOdd' hJ' hκ' cutC cutF lift r0 σ hcover
    (fun e=>(B e:ℂ)) (fun e=>(W (.inl e):ℂ)) (fun e=>(W (.inr e):ℂ))

/-- Literal physical q normal equation; actual q is the complete
unit-column physical Gram, not a generic symbolic Hessian. -/
theorem actualFlagshipBareStationaryMatrix432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ':0<step.J)(hκ':0<step.κ)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (B:FirstStationaryPotential M):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let L:=actualFlagshipBareJointPhysicalColumns432 steps step row data cutF read
    (actualFlagshipBareJointq432 steps step row data cutF read).mulVec
      (actualFlagshipBareStationaryTangent432 steps step B)=
    (Lᵀ).mulVec (actualFlagshipBarePhysicalNoiseLoad432 step B):=by
  have hAbs:=actualFlagshipBareEllCoverAbsFromHistory432 J steps hA hJ κmin hmin hκ row hRow
  exact actualFlagshipBareStationarityMatrixOfAllTests432 steps step row hAbs hNM cutC cutF
    lift r0 σ hcover read (actualFlagshipBareStationaryTangent432 steps step B) B
    (actualFlagshipBareStationaryAllRealTests432 J steps hA hJ κmin hmin hκ row hRow
      step hNM hL' hOdd' hJ' hκ' cutC cutF lift r0 σ hcover read B)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareStationaryAllRealTests432
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareStationaryMatrix432
