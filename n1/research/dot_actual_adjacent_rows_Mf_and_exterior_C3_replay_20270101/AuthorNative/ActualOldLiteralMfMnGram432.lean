import ActualOldEllRealityJDual432

/-! Actual positive original M_f and M_n Gram factors on the same
old bare chronological history. True T alias reversal remains
a literal source receipt; J and K may be supplied by actual old
uniform spectral roots and shifted PSD. No separate row Gram. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldLiteralMfGram432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(l:HistAlias step.L)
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
    let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
    (actualOrdinaryMf S step row p l)ᴴ*actualOrdinaryMf S step row p l=
      Jo*(actualRegularTAliasDual S step p l*actualModifiedHinv S row.σfine k*
         actualRegularTAlias S step p l)*Joᴴ:=by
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
      (Jf*K*T*actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p)=_
  dsimp only at hJo hTd
  rw [hJo]
  change (Jf*K*T*Joᴴ)ᴴ*(Jf*K*T*Joᴴ)=Jo*(actualRegularTAliasDual S step p l*K*T)*Joᴴ
  have hHerm:Kᴴ=K:=hK.1
  have hT:actualRegularTAliasDual S step p l=Tᴴ:=hTd
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hHerm,←hT]
  calc
    _=Jo*actualRegularTAliasDual S step p l*(K*(Jfᴴ*Jf))*K*T*Joᴴ:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [hKI,Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem actualOldLiteralMnGram432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(hκ:0<step.κ)(hD:(histD1star p)ᴴ=histD1 p)
    (hJo:let O:=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step
      actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
        (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ):
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
    (actualOrdinaryMn S step row p)ᴴ*actualOrdinaryMn S step row p=
      Jo*((step.κ:ℂ)⁻¹ • (histD1 p*histD1star p))*Joᴴ:=by
  unfold actualOrdinaryMn
  dsimp only at hJo ⊢
  rw [hJo]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hD,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs:((Real.sqrt step.κ:ℝ)⁻¹:ℂ)*((Real.sqrt step.κ:ℝ)⁻¹:ℂ)=(step.κ:ℂ)⁻¹:=by
    rw [←mul_inv,←Complex.ofReal_mul,Real.mul_self_sqrt hκ.le]
  simp only [Complex.ofReal_inv]
  rw [hs]
  simp only [Matrix.mul_assoc]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldLiteralMfGram432
#print axioms Step17Source.Occupied.HardTwo.actualOldLiteralMnGram432
