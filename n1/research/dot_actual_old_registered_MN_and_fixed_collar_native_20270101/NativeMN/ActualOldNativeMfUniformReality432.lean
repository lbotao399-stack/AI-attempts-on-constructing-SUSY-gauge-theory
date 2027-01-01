import ActualOldNativeMnUniformReality432
import ActualOldNativeModifiedHinvReality432
import ActualOldNativeMfUniformCellDifferentiable432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualOldNativeMfAliasReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(B:ActualRootBounds)(p:HistMomentum)
    (hp:∀i,(p i).im=0∧|(p i).re|≤Real.pi)(l:HistAlias step.L):
    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B
    actualOrdinaryMf S step row (-p) (actualOrdinaryNegativeAlias step l)=
      (actualOrdinaryMf S step row p l).map star:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B
  let k:=histAliasMomentum step.L p l
  let Jo:=actualJSymbol O row.σout row.cdout row.outRoot
  have hpN:ActualHistoryNumericalCube432 p:=fun i=>⟨(hp i).2.trans (by linarith),by simp [(hp i).1]⟩
  have hpR:=actualOldNumericalRealCompact432 p hpN (fun i=>(hp i).1)
  have hkN:=actualHistAliasNumericalCube432 step.L hOdd p hpN l
  have hkR:∀i,(k i).im=0:=by intro i;simp [k,histAliasMomentum,Complex.div_natCast_im,Complex.mul_im,(hp i).1]
  have hkC:=actualOldNumericalRealCompact432 k hkN hkR
  have hkReal:=actualHistoryRealCompactInsideCube432 _ hkC
  have hChoice:=actualOldHistAdjacentRowFineChoice432 J step.J κmin σ σ' γ B hmin hσ
  have hJf:=actualOldUniformJDual432 J steps hA hJ κmin hmin hκ row hChoice k hkC
  have hJfo:actualJSymbol S row.σfine row.cdfine row.fineRoot (-k)=
      (actualJSymbol S row.σfine row.cdfine row.fineRoot k).map star:=by
    ext i j
    exact congrArg (fun A:Matrix HistTwo HistDoubledTwo ℂ=>A j i) hJf
  have hL':∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1;omega
  have hOdd':∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hI:=actualOldHistoryModifiedHinvReality432 steps hOdd' hL' (fun s hs=>hmin.trans_le (hκ s hs)) σ hσ k hkReal
  change actualModifiedHinv S row.σfine (-k)=(actualModifiedHinv S row.σfine k).map star at hI
  have hTd:=actualOldUniformTAliasReality432 J steps step hA hOdd hL κmin hmin hκ hκs p hpN (fun i=>(hp i).1) l
  have hT:actualRegularTAlias S step (-p) (actualOrdinaryNegativeAlias step l)=
      (actualRegularTAlias S step p l).map star:=by
    ext i j
    exact congrArg (fun A:Matrix HistTwo HistTwo ℂ=>A j i) hTd
  have hJoD:actualComplexSymbolDual Jo p=(Jo p)ᴴ:=
    (actualOldAdjacentOutgoingJGramDual432 J steps step hA hOdd hL hK hJK hKJ κmin σ σ' γ
      hmin hκ hκs hσ' B p hpR).2.1
  have hJo:actualComplexSymbolDual Jo (-p)=(actualComplexSymbolDual Jo p).map star:=by
    ext i j
    have h:=congrArg (fun A:Matrix HistTwo HistDoubledTwo ℂ=>A i j) hJoD
    change Jo (-p) j i=star (Jo p j i) at h
    simp [actualComplexSymbolDual,h]
  change actualOrdinaryMf S step row (-p) (actualOrdinaryNegativeAlias step l)=
      (actualOrdinaryMf S step row p l).map star
  unfold actualOrdinaryMf
  dsimp only
  rw [actualOrdinaryNegativeAliasMomentum step hOdd p l]
  change actualJSymbol S row.σfine row.cdfine row.fineRoot (-k)*actualModifiedHinv S row.σfine (-k)*
    actualRegularTAlias S step (-p) (actualOrdinaryNegativeAlias step l)*actualComplexSymbolDual Jo (-p)=_
  rw [hJfo,hI,hT,hJo]
  simp only [actualMatrixConjMul432]
  rfl
theorem actualOldNativeMfCellUniformReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(B:ActualRootBounds)
    (r:XuGap.ActualNativeCanonicalLiftPath851.LiftVector)(p:HistMomentum)
    (hp:∀i,(p i).im=0∧|(p i).re|≤Real.pi):
    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B
    actualOrdinaryMfCell S step row r (-p)=(actualOrdinaryMfCell S step row r p).map star:=by
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B
  let E:=actualOrdinaryNegativeAliasEquiv432 step
  ext a b
  change actualOrdinaryMfCell S step row r (-p) a b=star (actualOrdinaryMfCell S step row r p a b)
  simp only [actualOrdinaryMfCell,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,star_sum,star_mul']
  rw [←Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro l _
  change Complex.exp (Complex.I*(∑i,histAliasMomentum step.L (-p) (actualOrdinaryNegativeAlias step l) i*(r i:ℂ))) *
      actualOrdinaryMf S step row (-p) (actualOrdinaryNegativeAlias step l) a b=_
  rw [actualOrdinaryNegativeAliasMomentum step hOdd p l,
    actualOldNativeMfAliasReality432 J steps step hA hJ hOdd hL hK hJK hKJ κmin σ σ' γ
      hmin hκ hκs hσ hσ' B p hp l]
  simp only [Matrix.map_apply]
  congr 1
  let k:=histAliasMomentum step.L p l
  change Complex.exp (Complex.I*(∑i:Fin 4,(-k) i*(r i:ℂ)))=
    (starRingEnd ℂ) (Complex.exp (Complex.I*(∑i:Fin 4,k i*(r i:ℂ))))
  rw [←Complex.exp_conj,map_mul,Complex.conj_I,map_sum]
  congr 1
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,mul_neg,neg_mul]
  apply congrArg (fun z:ℂ=>-(Complex.I*z))
  apply Finset.sum_congr rfl
  intro i _
  have hi:(k i).im=0:=by simp [k,histAliasMomentum,Complex.div_natCast_im,Complex.mul_im,(hp i).1]
  have h:(starRingEnd ℂ) (k i)=k i:=by apply Complex.ext <;> simp [hi]
  rw [map_mul,h]
  simp
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfAliasReality432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfCellUniformReality432
