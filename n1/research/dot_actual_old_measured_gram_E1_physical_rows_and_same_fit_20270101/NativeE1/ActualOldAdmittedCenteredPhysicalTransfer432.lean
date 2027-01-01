import ActualOldAdmittedPhysicalMeshLinearBank432

/-! Literal actual old uncut physical M transpose on the complete
centered fine and coarse mode bank. Every physical mesh transfer
receipt is produced by the same original admitted history. True
Fourier inversion/absolute cover of Mf and Mn remains explicit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
local notation "B"=>RegisteredBond M.val

theorem actualOldAdmittedCenteredPhysicalTransfer432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hOdd:step.L%2=1)(hL:3≤step.L)
    (hJ4:4≤step.J)(hJ:step.J≤J)(hJ':J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(complement:ActualRootBounds)
    (hNM:N.val=step.L*M.val)
    (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
      (restrictActualRealMomentum (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step
        (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement) (actualCenteredMidResidue step.L r))))
    (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step
        (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement))))
    (A:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)
    (B0:HistAlias M.val→Fin 4×Fin 3→ℂ)
    (γ:HistAlias M.val→Fin 3→ℂ):
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement
    let e:InputRow F B→ℂ:=fun r=>match r with
      | .inl f=>actualOldCompleteFineLinearModes432 steps step row A f
      | .inr q=>actualOldCompleteNoiseLinearModes432 step A B0 γ q
    let E:=actualOldCompleteCoarseLinearModes432 steps step row B0
    actualOldPhysicalComplexAction432
      (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row).transpose e=E:=by
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement
  let bank:=fun a:HistAlias M.val=>actualOldAdmittedPhysicalMeshLinearBank432 J steps step hA hOdd hL hJ4 hJ hJ'
    κmin σ σ' γ3 hmin hκ hκ' hσ hσ' complement a
  exact actualOldCompleteCenteredModeTransfer432 steps step row hMf hMn hNM hOdd (hmin.trans_le hκ') bank A B0 γ

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldAdmittedCenteredPhysicalTransfer432
