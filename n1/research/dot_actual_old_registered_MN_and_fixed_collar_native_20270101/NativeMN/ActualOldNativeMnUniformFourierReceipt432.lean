import ActualOldNativeMnUniformReality432
import ActualOldNativeMnUniformAnalytic432
import ActualOldNativeMnUniformWidthPositive432
import ActualOldFourierReceiptFromUniformBox432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix
theorem actualOldNativeMnUniformFourierReceipt432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ':0≤σ')(B:ActualRootBounds):
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step
        (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B))):=by
  let w:=actualOldNativeMnUniformWidth432 J step.J κmin σ' γ B
  let C:=actualOldNativeMnUniformConst432 step.J κmin σ' γ B
  have hw:0<w:=actualOldNativeMnUniformWidthPositive432 J step.J (by omega) κmin σ' γ hmin hσ' B
  have hC:0≤C:=by
    unfold C actualOldNativeMnUniformConst432 actualOldHistUniformDEntry432
    positivity
  apply actualOldFourierReceiptFromUniformBox432 _ w C hw hC
  · intro i j p hp
    exact (actualOldNativeMnUniformDifferentiable432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ hmin hκ hκs hσ' B p hp i j).differentiableWithinAt
  · exact actualOldNativeMnUniformLocalSeam432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ hmin hκ hκs B
  · intro p hp i j
    exact actualOldNativeMnUniformEntry432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ hmin hκ hκs hσ' B p hp i j
  · intro p hp i j
    exact congrArg (fun A:Matrix (Fin 4) HistDoubledTwo ℂ=>A i j)
      (actualOldNativeMnUniformReality432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ
        hmin hκ hκs hσ' B p hp)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMnUniformFourierReceipt432
