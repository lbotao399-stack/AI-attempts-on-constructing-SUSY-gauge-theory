import ActualOldNativeRealSymComplexBox432
import ActualOldNativeFstarUniformAnalytic432
import ActualOldFstarRealSymmetry432

/-! Actual ordinary real reversal on the same Fstar box from
actual real-section identity; analytic sharp is exact already
on all p. No new symmetry projection of Fstar. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualOldNativeFstarUniformRealitySharp432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w:ℝ)(hw:0<w)(hwu:w≤actualOldNativeFstarUniformWidth432 J step.J κmin σ σ')
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):
    let F:=actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C)
    (F (fun i=>-star (p i))).map star=F p ∧ (F (-p))ᵀ=F p:=by
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C
  let F:=actualOrdinaryFstar S step row
  have hwT:w≤actualOldNativeTUniformWidth432 J step.J κmin:=hwu.trans (min_le_left _ _)
  have hw0:w≤1/100:=hwT.trans (min_le_left _ _)
  have hEven:ActualHistoryEvenSplit432 S:=
    actualHistoryEvenSplitFold432 actualOldBarePoleSplit432 steps actualOrdinaryBareEvenSplit432
      (fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1)
  refine ⟨?_,actualCorrectedFstarSharp432 S step row hEven hOdd p⟩
  ext i j
  change star (F (fun i=>-star (p i)) i j)=F p i j
  apply actualOldNativeRealSymComplexBox432 (fun q=>F q i j) w hw
  · intro q hq
    have h:=actualOldNativeFstarUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu q hq
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp h) i)) j).differentiableAt
  · intro q hq hRe
    exact congrArg (fun M:Matrix HistTwo HistTwo ℂ=>M i j)
      (actualOldRealFstarReverse432 J steps step row hA hOdd hL κmin hmin hκ hκs hσ hσ' q
        (actualHistPhysicalBoxNumerical432 w hw0 q hq) hRe)
  · exact hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarUniformRealitySharp432
