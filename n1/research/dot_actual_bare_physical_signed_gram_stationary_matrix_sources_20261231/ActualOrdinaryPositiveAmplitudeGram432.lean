import ActualOrdinarySignedSixFaceGram432

/-! Actual complete direct positive rows' finite amplitude
sesquilinear contraction equals the true raw H six-face form.
No unproved covariance replacement of the modified inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualPositiveCurvatureAmplitude432 (S:ActualDiagonalPoleSplit)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum)(v:Fin 4→ℂ):
    HistDoubledTwo→ℂ:=
  (actualJSymbol S row.σfine row.cdfine row.fineRoot p*histD1 p).mulVec v

theorem actualComplexMatrixGramPair432 {I R:Type}[Fintype I][Fintype R]
    (B:Matrix R I ℂ)(u v:I→ℂ):
    (∑r:R,star ((B.mulVec u) r)*(B.mulVec v) r)=
      ∑i:I,star (u i)*((Bᴴ*B).mulVec v) i:=by
  simp only [Matrix.mulVec, dotProduct,Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum,map_mul]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  -- First sum row r, then left/right input indices. All sums finite.
  trans ∑i:I,∑j:I,∑r:R,(star (B r i)*star (u i))*(B r j*v j)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem actualHistoryCurvaturePairRaw432 (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(u v:Fin 4→ℂ)
    (hJ:(actualJSymbol S row.σfine row.cdfine row.fineRoot p)ᴴ*
      actualJSymbol S row.σfine row.cdfine row.fineRoot p=actualModifiedH S row.σfine p)
    (hH:IsUnit (actualRegularHsymbol S p))(hK:IsUnit (actualModifiedHinv S row.σfine p)):
    (∑r:HistDoubledTwo,star (actualPositiveCurvatureAmplitude432 S row p u r)*
      actualPositiveCurvatureAmplitude432 S row p v r)=
      actualHistorySixFaceGram432 S p u v:=by
  let J:=actualJSymbol S row.σfine row.cdfine row.fineRoot p
  let D:=histD1 p
  let H:=actualRegularHsymbol S p
  change (∑r:HistDoubledTwo,star (((J*D).mulVec u) r)*((J*D).mulVec v) r)=_
  simp_rw [←Matrix.mulVec_mulVec]
  have hGram:=actualComplexMatrixGramPair432 J (D.mulVec u) (D.mulVec v)
  rw [hGram,hJ]
  have he:actualModifiedH S row.σfine p*(histD1 p)=H*D:=
    actualHistoryModifiedH_d1_432 S row.σfine p hH hK
  rw [Matrix.mulVec_mulVec,he,←Matrix.mulVec_mulVec]
  unfold actualHistorySixFaceGram432
  simp only [H,actualRegularHsymbol,Matrix.diagonal_mulVec,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualOrdinaryBarePositiveAmplitudeGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2))(u v:Fin 4→ℂ):
    let S:=actualOrdinaryBareDiagonalHistory432 steps
    (∑r:HistDoubledTwo,star (actualPositiveCurvatureAmplitude432 S row p u r)*
      actualPositiveCurvatureAmplitude432 S row p v r)=actualHistorySixFaceGram432 S p u v:=by
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1;omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hr,hx⟩:=actualHistRealCompactCoordinates432 p hp
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hx i).trans_lt (by linarith [Real.pi_pos])⟩
  exact actualHistoryCurvaturePairRaw432 S row p u v
    (actualOrdinaryBareUniformJGram432 J steps hA hJ κmin hmin hκ row hRow p hp)
    (actualOrdinaryBareHPosDefReal432 steps hL hκ0 p hReal).isUnit
    (actualBareModifiedHistoryHinvPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg p hReal).isUnit

theorem actualOrdinaryCompoundPositiveAmplitudeGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2))(u v:Fin 4→ℂ):
    let S:=actualDiagonalHistory steps
    (∑r:HistDoubledTwo,star (actualPositiveCurvatureAmplitude432 S row p u r)*
      actualPositiveCurvatureAmplitude432 S row p v r)=actualHistorySixFaceGram432 S p u v:=by
  let S:=actualDiagonalHistory steps
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1;omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hr,hx⟩:=actualHistRealCompactCoordinates432 p hp
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hx i).trans_lt (by linarith [Real.pi_pos])⟩
  exact actualHistoryCurvaturePairRaw432 S row p u v
    (actualDiagonalHistoryUniformJGram432 J steps hA hJ κmin hmin hκ row hRow p hp)
    (actualDiagonalHistoryHPosDefReal432 steps hL hκ0 p hReal).isUnit
    (actualModifiedHistoryHinvPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg p hReal).isUnit

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoryCurvaturePairRaw432
