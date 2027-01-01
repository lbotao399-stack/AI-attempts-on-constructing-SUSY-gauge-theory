import ActualOldNativeMfUniformCellDifferentiable432
import ActualOldNativeMfCellComplexSeam432
import ActualOldNativeMfUniformConstantNonnegative432
import ActualOldNativeMfCellFourierDecay432

/-! Literal actual original M_f before-L Fourier decay now receives
all three genuine source inputs from the same admitted history:
cell differentiability, cell local seam, and uniform alias cap. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open scoped BigOperators Matrix
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851

theorem actualOldNativeMfUniformCellSeam432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w:ℝ)(hw:0<w)(hwu:w≤actualOldNativeMfUniformWidth432 J step.J κmin σ σ' γ3 C)
    (r:XuGap.ActualNativeCanonicalLiftPath851.LiftVector)(a b:HistDoubledTwo):
    ActualPhysicalScalarLocalSeam432 (fun q=>actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C) r q a b) w:=by
  have hLo:∀s∈steps,1<s.L:=by
    intro s hs
    have hh:=(actualHistAdmissionWidths432 J steps hA s hs).2.1
    omega
  have hκo:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hwp:w<Real.pi:=by
    have hTWidth:w≤actualOldNativeTUniformWidth432 J step.J κmin:=hwu.trans (min_le_left _ _)
    have hw0:w≤1/100:=hTWidth.trans (min_le_left _ _)
    linarith [Real.pi_gt_three]
  have hD:=actualOldNativeMfUniformCellDifferentiable432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu r
  intro p axis hp hq
  exact congrArg (fun B=>B a b)
    (actualOldNativeMfCellComplexSeam432 steps step _ hLo hκo (by omega) (hmin.trans_le hκs)
      r w hw hwp hD p axis hp hq)

theorem actualOldNativeMfUniformCellFourierDecay432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwu:w≤actualOldNativeMfUniformWidth432 J step.J κmin σ σ' γ3 C)
    (r z:XuGap.ActualNativeCanonicalLiftPath851.LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(a b:HistDoubledTwo):
    |(actualPhysicalScalarComplexCoeff432
      (fun p=>actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step
        (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C) r (fun i=>(p i:ℂ)) a b) z).re|≤
      ((Real.exp (2*w)*actualOldNativeMfUniformConstant432 J step.J κmin σ σ' γ3 w C*
        (∑' q:ℤ,actualHistIntegerWeight432 q)^4)/(step.L:ℝ)^2)*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  have hw:0<w:=hη.trans hηw
  apply actualOldNativeMfCellFourierDecay432 _ step _ r z η w _ hη hηw
    (actualOldNativeMfUniformConstantNonnegative432 J step.J κmin σ σ' γ3 w C hmin hσ hw.le)
      (by omega) hr a b
  · intro p hp
    exact (actualOldNativeMfUniformCellDifferentiable432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu r p hp a b).differentiableWithinAt
  · exact actualOldNativeMfUniformCellSeam432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu r a b
  · intro p hp l a' b'
    exact actualOldNativeMfUniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu p hp l a' b'

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfUniformCellFourierDecay432
