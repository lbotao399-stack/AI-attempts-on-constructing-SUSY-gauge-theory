import ActualOldOrdinaryComplementDefinitionCore432
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Actual complete corrected ordinary M,N Gram identity with one
fine counting factor L^4. The local contour and actual physical row
receipts are explicit in the preceding theorem; no arbitrary
orthogonal complement. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOrdinaryNRowSplitGram432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(p:HistMomentum):
    (actualOrdinaryN S step row p)ᴴ*actualOrdinaryN S step row p=
      (actualOrdinaryNtop S step row p)ᴴ*actualOrdinaryNtop S step row p+
      (actualOrdinaryNbottom S step row p)ᴴ*actualOrdinaryNbottom S step row p:=by
  ext i j
  simp [Matrix.mul_apply,Matrix.add_apply,Matrix.conjTranspose_apply,
    actualOrdinaryN,Fintype.sum_sum_type]

theorem actualOrdinaryCorrectedMnGram432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(p:HistMomentum)
    (hκ:0<step.κ)(hD:(histD1star p)ᴴ=histD1 p)
    (hJd:let O:=actualOrdinaryPoleStep S step
      actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
        (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ):
    let O:=actualOrdinaryPoleStep S step
    let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
    (actualOrdinaryMn S step row p)ᴴ*actualOrdinaryMn S step row p=
      Jo*((step.κ:ℂ)⁻¹ • (histD1 p*histD1star p))*Joᴴ:=by
  unfold actualOrdinaryMn
  dsimp only at hJd ⊢
  rw [hJd]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hD,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h:(((Real.sqrt step.κ)⁻¹:ℝ):ℂ)*(((Real.sqrt step.κ)⁻¹:ℝ):ℂ)=(step.κ:ℂ)⁻¹:=by
    rw [←Complex.ofReal_mul,←Complex.ofReal_inv]
    congr 1
    rw [←mul_inv,Real.mul_self_sqrt hκ.le]
  rw [h]
  simp only [Matrix.mul_assoc]

theorem actualOrdinaryCorrectedWholeGram432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(p:HistMomentum)
    (hJ:let O:=actualOrdinaryPoleStep S step
      (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ*
        actualJSymbol O row.σout row.cdout row.outRoot p=actualModifiedH O row.σout p)
    (hK:let O:=actualOrdinaryPoleStep S step
      (actualModifiedHinv O row.σout p).IsHermitian ∧
        IsUnit (actualModifiedHinv O row.σout p))
    (hJd:let O:=actualOrdinaryPoleStep S step
      actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
        (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ)
    (hMf:∀l:HistAlias step.L,let k:=histAliasMomentum step.L p l
      let O:=actualOrdinaryPoleStep S step
      let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
      (actualOrdinaryMf S step row p l)ᴴ*actualOrdinaryMf S step row p l=
        Jo*(actualRegularTAliasDual S step p l*actualModifiedHinv S row.σfine k*
          actualRegularTAlias S step p l)*Joᴴ)
    (hMn:let O:=actualOrdinaryPoleStep S step
      let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
      (actualOrdinaryMn S step row p)ᴴ*actualOrdinaryMn S step row p=
        Jo*((step.κ:ℂ)⁻¹ • (histD1 p*histD1star p))*Joᴴ)
    (hNb:let O:=actualOrdinaryPoleStep S step
      let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
      (actualOrdinaryNbottom S step row p)ᴴ*actualOrdinaryNbottom S step row p=
        Jo*actualOrdinaryZstar S step row p*Joᴴ):
    (step.L:ℂ)^4 • (∑l:HistAlias step.L,
       (actualOrdinaryMf S step row p l)ᴴ*actualOrdinaryMf S step row p l)+
      (actualOrdinaryMn S step row p)ᴴ*actualOrdinaryMn S step row p+
      (actualOrdinaryN S step row p)ᴴ*actualOrdinaryN S step row p=1:=by
  let O:=actualOrdinaryPoleStep S step
  let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
  let K:=actualModifiedHinv O row.σout p
  let P:=Jo*K*Joᴴ
  have hKI:K*(Joᴴ*Jo)=1:=by
    rw [show Joᴴ*Jo=K⁻¹ from hJ,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.2)]
  have hPP:P*P=P:=by
    calc
      _=Jo*(K*(Joᴴ*Jo))*K*Joᴴ:=by unfold P; simp only [Matrix.mul_assoc]
      _=_:=by rw [hKI,Matrix.mul_one]
  have hPH:Pᴴ=P:=by
    unfold P
    have hHerm:Kᴴ=K:=hK.1
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hHerm,Matrix.mul_assoc]
  have hTop:actualOrdinaryNtop S step row p=1-P:=by
    unfold actualOrdinaryNtop actualOrdinaryPj
    dsimp only at hJd ⊢
    rw [hJd]
  have hTopGram:(actualOrdinaryNtop S step row p)ᴴ*actualOrdinaryNtop S step row p=1-P:=by
    rw [hTop,Matrix.conjTranspose_sub,hPH,Matrix.conjTranspose_one]
    calc
      _=1-P-P+P*P:=by noncomm_ring
      _=_:=by rw [hPP]; abel
  have hFine:(step.L:ℂ)^4 • (∑l:HistAlias step.L,
      (actualOrdinaryMf S step row p l)ᴴ*actualOrdinaryMf S step row p l)=
      Jo*actualTMetricGram S step row p*Joᴴ:=by
    simp_rw [hMf]
    unfold actualTMetricGram
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]
    rfl
  rw [actualOrdinaryNRowSplitGram432,hFine,hMn,hTopGram,hNb]
  have hTotal:Jo*actualTMetricGram S step row p*Joᴴ+
    Jo*((step.κ:ℂ)⁻¹ • (histD1 p*histD1star p))*Joᴴ+
    Jo*actualOrdinaryZstar S step row p*Joᴴ=P:=by
    unfold actualOrdinaryZstar P
    change _+_+Jo*(K-actualTMetricGram S step row p-((step.κ:ℂ)⁻¹) • (histD1 p*histD1star p))*Joᴴ=Jo*K*Joᴴ
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    abel
  calc
    _=(Jo*actualTMetricGram S step row p*Joᴴ+
      Jo*((step.κ:ℂ)⁻¹ • (histD1 p*histD1star p))*Joᴴ+
      Jo*actualOrdinaryZstar S step row p*Joᴴ)+(1-P):=by abel
    _=1:=by rw [hTotal]; abel

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryCorrectedWholeGram432
