import ActualOldNativeMfUniformCellFourierDecay432
import ActualOldNativeRegisteredMfOriginalWeightedMass432

/-! Direct complete physical row/column and fixed stored-link hit
bounds for the original actual admitted old M_f, no abstract
numerical/differentiability/seam callbacks. True copied Ubar
and literal physical bounded lift cut unchanged. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldNativeRegisteredMfUniformWeightedMass432
    {N M:ℕ+}[NeZero N.val][NeZero M.val]
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwu:w≤actualOldNativeMfUniformWidth432 J step.J κmin σ σ' γ3 C)
    (hNM:N.val=step.L*M.val)(Ubar:Config N.val)(R:ℕ):
    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C
    let K:=actualOldNativeRegisteredMfFourierStripK432 w (actualOldNativeMfUniformConstant432 J step.J κmin σ σ' γ3 w C)
    (∀(x:Site N.val)(a:HistDoubledTwo×Fin 3),
      Summable (fun z=>actualOldNativeRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x z a)∧
      (∑u:Fin 4→Fin (2*R+1),actualOldNativeRegisteredMfRowLiftMass432 (M:=M)
        step S row Ubar R η x (boundedLiftVector R u) a)≤
        36*K/(step.L:ℝ)^2*Real.exp (2*η)*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4)∧
    (∀(y:Site M.val)(b:HistDoubledTwo×Fin 3),
      Summable (fun z=>actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y z b)∧
      (∑u:Fin 4→Fin (2*R+1),actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y (boundedLiftVector R u) b)≤
        36*K*(step.L:ℝ)^2*Real.exp (2*η)*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4)∧
    (∀q:Link N.val,
      Summable (actualOldNativeRegisteredMfHitLiftMass432 step S row Ubar R η q)∧
      (∑u:Fin 4→Fin (2*R+1),actualOldNativeRegisteredMfHitLiftMass432 step S row Ubar R η q (boundedLiftVector R u))≤
        1296*K*(step.L:ℝ)^3*Real.exp (2*η)*(4+4/η)*
          ((1+Real.exp (-(η/4)))/(1-Real.exp (-(η/4))))^4):=by
  dsimp only
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C
  let C0:=actualOldNativeMfUniformConstant432 J step.J κmin σ σ' γ3 w C
  have hw:0<w:=hη.trans hηw
  have hC0:0≤C0:=actualOldNativeMfUniformConstantNonnegative432 J step.J κmin σ σ' γ3 w C hmin hσ hw.le
  apply actualOldNativeRegisteredMfOriginalWeightedMass432 step hNM S row η w C0 hη hηw hC0 (by omega) hOdd
  · intro x a b p hp
    exact (actualOldNativeMfUniformCellDifferentiable432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu
      (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) p hp a b).differentiableWithinAt
  · intro x a b
    exact actualOldNativeMfUniformCellSeam432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu
      (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) a b
  · intro p hp l a b
    exact actualOldNativeMfUniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu p hp l a b

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfUniformWeightedMass432
