import ActualOldUncutPhysicalMNGramCore432
import ActualOrdinaryCorrectedTDualCountingCore432

/-! Exact symbol transfer for arbitrary physical fine potential,
not only the stationary minimizer. The corrected T dual transfer
is the actual old Wilson-start theorem at the real coarse mesh. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open scoped BigOperators Matrix

theorem actualOldFineLinearSymbolTransfer432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hodd:step.L%2=1)(p:HistMomentum)
    (hr:ActualOrdinaryCorrectedTTransferAt432 (actualOldDiagonalHistory432 steps) step (-p))
    (l:HistAlias step.L)
    (hJ:let S:=actualOldDiagonalHistory432 steps
      let k:=histAliasMomentum step.L p l
      let Jf:=actualJSymbol S row.σfine row.cdfine row.fineRoot k
      Jfᴴ*Jf=actualModifiedH S row.σfine k)
    (hK:let S:=actualOldDiagonalHistory432 steps
      let k:=histAliasMomentum step.L p l
      (actualModifiedHinv S row.σfine k).IsHermitian ∧
        IsUnit (actualModifiedHinv S row.σfine k))
    (hTd:let S:=actualOldDiagonalHistory432 steps
      actualRegularTAliasDual S step p l=(actualRegularTAlias S step p l)ᴴ)
    (hJo:let O:=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step
      actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
        (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ):
    let S:=actualOldDiagonalHistory432 steps
    let k:=histAliasMomentum step.L p l
    let O:=actualOrdinaryPoleStep S step
    (actualOrdinaryMf S step row p l)ᴴ*
       (actualJSymbol S row.σfine row.cdfine row.fineRoot k*histD1 k)=
      (1/(step.L:ℂ)^4) • (actualJSymbol O row.σout row.cdout row.outRoot p*
        (histD1 p*histF1Diag step k)):=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  let Jf:=actualJSymbol S row.σfine row.cdfine row.fineRoot k
  let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
  let K:=actualModifiedHinv S row.σfine k
  let T:=actualRegularTAlias S step p l
  have hKI:K*(Jfᴴ*Jf)=1:=by
    rw [hJ]
    unfold actualModifiedH
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.2)
  change (Jf*K*T*actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p)ᴴ*
    (Jf*histD1 k)=_
  dsimp only at hJo hTd
  rw [hJo]
  change (Jf*K*T*Joᴴ)ᴴ*(Jf*histD1 k)=_
  have hHerm:Kᴴ=K:=hK.1
  have hT:actualRegularTAliasDual S step p l=Tᴴ:=hTd
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hHerm,←hT]
  calc
    _=Jo*actualRegularTAliasDual S step p l*(K*(Jfᴴ*Jf))*histD1 k:=by simp only [Matrix.mul_assoc]
    _=Jo*(actualRegularTAliasDual S step p l*histD1 k):=by rw [hKI,Matrix.mul_one,Matrix.mul_assoc]
    _=_:=by rw [actualCorrectedTRealDualAtAlias432 S step hodd p hr l,Matrix.mul_smul]

theorem actualOldNoiseLinearSymbolTransfer432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(p:HistMomentum)
    (hκ:0<step.κ)(hD:(histD1star p)ᴴ=histD1 p)
    (hJo:let O:=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step
      actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
        (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ):
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    (actualOrdinaryMn S step row p)ᴴ*
      ((Real.sqrt step.κ:ℂ) • (1:Matrix (Fin 4) (Fin 4) ℂ))=
      actualJSymbol O row.σout row.cdout row.outRoot p*histD1 p:=by
  unfold actualOrdinaryMn
  dsimp only at hJo ⊢
  rw [hJo]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hD,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul]
  have h:(Real.sqrt step.κ:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hκ).ne'
  rw [Complex.ofReal_inv,mul_inv_cancel₀ h,one_smul]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.actualOldFineLinearSymbolTransfer432
#print axioms Step17Source.Occupied.HardTwo.actualOldNoiseLinearSymbolTransfer432
