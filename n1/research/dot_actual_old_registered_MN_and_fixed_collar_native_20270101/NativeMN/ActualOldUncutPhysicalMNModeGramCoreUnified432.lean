import ActualOldUncutPhysicalMNActualPairsRetryUnified432
/-! Actual full physical gauge Gram on the registered coarse mesh
basis. The diagonal momentum block is the actual corrected whole
M/N symbol (not a new Gram hypothesis). Cross momentum blocks
vanish from the same physical parent character. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps

/-- The symbol receipts are the actual corrected T metric, roots,
and complement bank, all on the same old Wilson-start history. -/
structure ActualOldCorrectedMeshSymbolGramInputs432 (p:HistMomentum) where
  hJ:let O:=actualOrdinaryPoleStep S step
     (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ*
       actualJSymbol O row.σout row.cdout row.outRoot p=actualModifiedH O row.σout p
  hK:let O:=actualOrdinaryPoleStep S step
     (actualModifiedHinv O row.σout p).IsHermitian ∧
       IsUnit (actualModifiedHinv O row.σout p)
  hJd:let O:=actualOrdinaryPoleStep S step
     actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
       (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ
  hMf:∀l:HistAlias step.L,let k:=histAliasMomentum step.L p l
     let O:=actualOrdinaryPoleStep S step
     let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
     (actualOrdinaryMf S step row p l)ᴴ*actualOrdinaryMf S step row p l=
       Jo*(actualRegularTAliasDual S step p l*actualModifiedHinv S row.σfine k*
         actualRegularTAlias S step p l)*Joᴴ
  hMn:let O:=actualOrdinaryPoleStep S step
     let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
     (actualOrdinaryMn S step row p)ᴴ*actualOrdinaryMn S step row p=
       Jo*((step.κ:ℂ)⁻¹ • (histD1 p*histD1star p))*Joᴴ
  hNb:let O:=actualOrdinaryPoleStep S step
     let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
     (actualOrdinaryNbottom S step row p)ᴴ*actualOrdinaryNbottom S step row p=
       Jo*actualOrdinaryZstar S step row p*Joᴴ

variable (hMf:∀r:MidResidue step.L,ActualOldFourierSymbolReceipt432
  (restrictActualRealMomentum (actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row (actualCenteredMidResidue step.L r))))
variable (hMn:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryMn (actualOldDiagonalHistory432 steps) step row)))
variable (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN (actualOldDiagonalHistory432 steps) step row)))
variable (hNM:N.val=step.L*M.val)
include hMf hMn hN hNM in
theorem actualOldPhysicalMNModeWholeGram432
    (bank:∀a:HistAlias M.val,ActualOldCorrectedMeshSymbolGramInputs432 steps step row (actualOldMeshP432 a))
    (a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    let L0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let K0:=actualOldUncutFlatN432 (M:=M) steps step row
    let u:=actualOldFullCoarseBasis432 a v c
    let z:=actualOldFullCoarseBasis432 b w d
    actualOldPhysicalInner432 (actualOldPhysicalComplexAction432 L0 u)
      (actualOldPhysicalComplexAction432 L0 z)+
      actualOldPhysicalInner432 (actualOldPhysicalComplexAction432 K0 u)
        (actualOldPhysicalComplexAction432 K0 z)=actualOldPhysicalInner432 u z:=by
  dsimp only
  have hF:=actualOldPhysicalMNFinePair432 (N:=N) steps step row hMf hMn hNM a b v w c d
  have hB:=actualOldPhysicalMNNoisePair432 (N:=N) steps step row hMf hMn a b v w c d
  have hNpair:=actualOldPhysicalMNComplementPair432 steps step row hN a b v w c d
  dsimp only at hF hB hNpair
  unfold actualOldPhysicalInner432 at ⊢
  rw [Fintype.sum_sum_type,hF,hB]
  change _+actualOldPhysicalInner432 _ _=actualOldPhysicalInner432 _ _
  rw [hNpair,actualOldFullCoarseBasisPair432]
  by_cases hab:a=b <;> by_cases hc:c=d
  · subst b d
    let G:=bank a
    have hG:=congrArg (fun A:Matrix HistDoubledTwo HistDoubledTwo ℂ=>A v w)
      (actualOrdinaryCorrectedWholeGram432 S step row (actualOldMeshP432 a)
        G.hJ G.hK G.hJd G.hMf G.hMn G.hNb)
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
      Matrix.one_apply] at hG
    simp
    let x:ℂ:=∑l:HistAlias step.L,
      ((actualOrdinaryMf S step row (actualOldMeshP432 a) l)ᴴ*
        actualOrdinaryMf S step row (actualOldMeshP432 a) l) v w
    let y:ℂ:=((actualOrdinaryMn S step row (actualOldMeshP432 a))ᴴ*
        actualOrdinaryMn S step row (actualOldMeshP432 a)) v w
    let z:ℂ:=((actualOrdinaryN S step row (actualOldMeshP432 a))ᴴ*
        actualOrdinaryN S step row (actualOldMeshP432 a)) v w
    change (M.val:ℂ)^4*(step.L:ℂ)^4*x+(M.val:ℂ)^4*y+(M.val:ℂ)^4*z=_
    change (step.L:ℂ)^4*x+y+z=(if v=w then 1 else 0) at hG
    calc
      _=(M.val:ℂ)^4*((step.L:ℂ)^4*x+y+z):=by ring
      _=_:=by rw [hG]; by_cases hv:v=w <;> simp [hv]
  all_goals simp [hab,hc]


end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldPhysicalMNModeWholeGram432
