import ActualOldNativeScheduledPhysicalMeshGram432
import ActualOldNativeMnUniformFourierReceipt432
import ActualOldNativeMfUniformFourierReceipt432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
open MeasureTheory
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeScheduledUncutPhysicalMN432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryN (actualOldDiagonalHistory432 steps) step
        (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D)))):
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let K0:=actualOldUncutFlatN432 (M:=M) steps step row
    L0.transpose*L0+K0.transpose*K0=1:=by
  let K:=step.J
  let σ:=actualOldNativeC3StageSigma432 J κmin D
  let σ':=actualOldNativeC3StageSigma432 K κmin D
  let γ:=actualOldNativeC3ScheduledGamma432 J K κmin D
  let B:=actualOldNativeC3ScheduledRootBounds432 J K κmin D
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  have hσ:0≤σ:=(actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hσ':0≤σ':=(actualOldNativeC3StageSigmaPositive432 K κmin D).le
  have hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row (actualCenteredMidResidue step.L r))) :=
    fun r=>actualOldNativeMfUniformFourierReceipt432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ hmin hκ hκs hσ hσ' B _ (actualOldCenteredMidResidueAbs432 step.L step.hL r)
  have hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step row)):=
    actualOldNativeMnUniformFourierReceipt432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ
      hmin hκ hκs hσ' B
  exact actualOldUncutPhysicalMNGram432 steps step row hMf hMn hN hNM
    (actualOldNativeScheduledPhysicalMeshGram432 J steps step hA hJ hOdd hL hK hJK hKJ κmin
      hmin hκ hκs D hD hDen hBlock)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledUncutPhysicalMN432
