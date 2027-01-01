import ActualOldUncutSymbolTransferUnified432

/-! True old admitted adjacent row: no abstract J, K, T or dual receipts.
The actual old regular real history supplies both corrected transfer
columns and both numerical J contours on the very same chronology. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldAdmittedLinearSymbolTransfer432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hOdd:step.L%2=1)(hL:3≤step.L)
    (hJ4:4≤step.J)(hJ:step.J≤J)(hJ':J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (hκ':κmin≤step.κ)(hσ:0≤σ)(hσ':0≤σ')
    (complement:ActualRootBounds)(p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0):
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    (∀ l:HistAlias step.L,
      let k:=histAliasMomentum step.L p l
      (actualOrdinaryMf S step row p l)ᴴ*(actualJSymbol S row.σfine row.cdfine row.fineRoot k*histD1 k)=
      (1/(step.L:ℂ)^4) • (actualJSymbol O row.σout row.cdout row.outRoot p*
        (histD1 p*histF1Diag step k)))∧
    (actualOrdinaryMn S step row p)ᴴ*
      ((Real.sqrt step.κ:ℂ) • (1:Matrix (Fin 4) (Fin 4) ℂ))=
      actualJSymbol O row.σout row.cdout row.outRoot p*histD1 p:=by
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 complement
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  have hz:1≤J:=by omega
  have hc:=actualOldNumericalRealCompact432 p hp hr
  have hReal:=actualHistoryRealCompactInsideCube432 _ hc
  have hn:ActualHistoryRealCube432 (-p):=by
    intro i
    rw [Pi.neg_apply,Complex.neg_re,Complex.neg_im,hr i,neg_zero,abs_neg]
    exact ⟨rfl,(hReal i).2⟩
  have htr:ActualOrdinaryCorrectedTTransferAt432 S step (-p):=
    actualOrdinaryBareCorrectedTRealTransfer432 steps step
      (fun s hs=>hmin.trans_le (hκ s hs)) (hmin.trans_le hκ') (by omega) (-p) hn
  have hjo:=actualOldAdjacentOutgoingJGramDual432 J steps step hA hOdd hL hJ4 hJ hJ'
    κmin σ σ' γ3 hmin hκ hκ' hσ' complement p hc
  constructor
  · intro l
    have hj:=actualOldAdjacentFineAliasJGram432 J steps step hA hz hOdd κmin σ σ' γ3
      hmin hκ hσ complement p hp hr l
    have ht:=actualOldUniformTAliasReality432 J steps step hA hOdd hL κmin hmin hκ hκ' p hp hr l
    exact actualOldFineLinearSymbolTransfer432 steps step row hOdd p htr l hj.1 hj.2 ht hjo.2.1
  · have hD:(histD1star p)ᴴ=histD1 p:=by
      have h:=actualHistD1ReverseConj432 p hr
      ext i j
      simp [histD1star,Matrix.conjTranspose_apply,h]
    exact actualOldNoiseLinearSymbolTransfer432 steps step row p (hmin.trans_le hκ') hD hjo.2.1

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAdmittedLinearSymbolTransfer432
