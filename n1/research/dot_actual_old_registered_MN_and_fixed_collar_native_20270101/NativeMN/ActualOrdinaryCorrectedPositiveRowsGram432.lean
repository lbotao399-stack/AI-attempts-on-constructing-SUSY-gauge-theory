import ActualHistoryC3SymmetricFactor432
import ActualOrdinaryCorrectedComplementDeficitDecomposition432
import ActualPositiveContourSpectralRoot432

/-! Actual physical M,N Gram ledger at a real momentum. One
fine-cell L^4 weight, one coarse noise, actual J and C3 contour
roots, and the genuine Fstar identity; no supplied replacement
M or N. The named real spectral/curvature receipts are
supplied by the preceding corrected actual source. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOrdinaryCorrectedMfGram432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(l:HistAlias step.L)
    (hJ:let k:=histAliasMomentum step.L p l
      (actualJSymbol S row.σfine row.cdfine row.fineRoot k)ᴴ*
        actualJSymbol S row.σfine row.cdfine row.fineRoot k=actualModifiedH S row.σfine k)
    (hK:let k:=histAliasMomentum step.L p l
      (actualModifiedHinv S row.σfine k).IsHermitian ∧
      IsUnit (actualModifiedHinv S row.σfine k))
    (hTd:actualRegularTAliasDual S step p l=(actualRegularTAlias S step p l)ᴴ)
    (hJd:let O:=actualOrdinaryPoleStep S step
      actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
        (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ):
    let k:=histAliasMomentum step.L p l
    let O:=actualOrdinaryPoleStep S step
    let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
    (actualOrdinaryMf S step row p l)ᴴ*actualOrdinaryMf S step row p l=
      Jo*(actualRegularTAliasDual S step p l*actualModifiedHinv S row.σfine k*
        actualRegularTAlias S step p l)*Joᴴ:=by
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  let Jf:=actualJSymbol S row.σfine row.cdfine row.fineRoot k
  let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
  let K:=actualModifiedHinv S row.σfine k
  let T:=actualRegularTAlias S step p l
  have hKI:K*(Jfᴴ*Jf)=1:=by
    rw [show Jfᴴ*Jf=K⁻¹ from hJ,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.2)]
  unfold actualOrdinaryMf
  dsimp only at hJd ⊢
  rw [hJd,hTd]
  have hHerm:Kᴴ=K:=hK.1
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  change (Jo*(Tᴴ*(Kᴴ*Jfᴴ)))*(Jf*K*T*Joᴴ)=Jo*(Tᴴ*K*T)*Joᴴ
  rw [hHerm]
  calc
    _=Jo*Tᴴ*(K*(Jfᴴ*Jf))*K*T*Joᴴ:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [hKI]; simp only [Matrix.mul_one,Matrix.mul_assoc]

theorem actualOrdinaryCorrectedNbottomGram432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(p:HistMomentum)
    (hC:let C:=actualOrdinaryC3 S step row p
      C.IsHermitian)
    (hm:0<row.complementRoot.lower)
    (hLow:∀i,row.complementRoot.lower≤hC.eigenvalues i)
    (hHigh:∀i,hC.eigenvalues i≤row.complementRoot.upper)
    (hK:let O:=actualOrdinaryPoleStep S step
      (actualModifiedHinv O row.σout p).IsHermitian ∧
        IsUnit (actualModifiedHinv O row.σout p))
    (hD:(histDnext 2 p)ᴴ=histDnextStar 2 p)
    (hC3:histDnextStar 2 p*actualOrdinaryC3 S step row p*histDnext 2 p=
      actualOrdinaryFstar S step row p)
    (hJd:let O:=actualOrdinaryPoleStep S step
      actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
        (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ):
    let O:=actualOrdinaryPoleStep S step
    let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
    (actualOrdinaryNbottom S step row p)ᴴ*actualOrdinaryNbottom S step row p=
      Jo*actualOrdinaryZstar S step row p*Joᴴ:=by
  let O:=actualOrdinaryPoleStep S step
  let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
  let K:=actualModifiedHinv O row.σout p
  let A:=actualOrdinaryC3root S step row p
  have hAG:Aᴴ*A=actualOrdinaryC3 S step row p:=
    actualPositiveContourRootGram432 row.complementRoot.lower row.complementRoot.upper
      (actualOrdinaryC3 S step row) p hm hC hLow hHigh
  have hKI:K*K⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.2)
  have hIK:K⁻¹*K=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.2)
  unfold actualOrdinaryNbottom
  dsimp only at hJd ⊢
  rw [hJd]
  have hHerm:Kᴴ=K:=hK.1
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hD]
  change (Jo*(Kᴴ*(histDnextStar 2 p*Aᴴ)))*(A*histDnext 2 p*K*Joᴴ)=Jo*actualOrdinaryZstar S step row p*Joᴴ
  rw [hHerm]
  calc
    _=Jo*K*(histDnextStar 2 p*(Aᴴ*A)*histDnext 2 p)*K*Joᴴ:=by simp only [Matrix.mul_assoc]
    _=Jo*K*actualOrdinaryFstar S step row p*K*Joᴴ:=by rw [hAG,hC3]
    _=Jo*((K*K⁻¹)*actualOrdinaryZstar S step row p*(K⁻¹*K))*Joᴴ:=by
      unfold actualOrdinaryFstar actualModifiedH; simp only [Matrix.mul_assoc]; rfl
    _=_:=by rw [hKI,hIK,Matrix.one_mul,Matrix.mul_one]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryCorrectedMfGram432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryCorrectedNbottomGram432
