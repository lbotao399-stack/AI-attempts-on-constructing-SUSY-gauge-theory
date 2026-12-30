import B7OriginalActualRectMode432

open Matrix Equiv
open scoped BigOperators
noncomputable section

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Equiv U08Rect
noncomputable section
variable {r m:ℕ}
abbrev QRows (m r:ℕ):=Matrix (PIndex m) (PIndex r) ℂ
def QRect (W:QRows m r):Prop:=W*Jstd r=Jstd m*W.map star

def samePairDiagonal (w:Fin m→ℝ):QMat m:=diagonal fun p=>(w p.1:ℂ)

theorem actualPairedWeight (w:Fin m→ℝ):
    samePairDiagonal w*Jstd m=weightedPair (fun i=> (w i:ℂ)):=by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [samePairDiagonal,Matrix.diagonal_mul]
  by_cases h:i=j
  · subst j
    cases b <;> cases c <;> simp [Jstd,Paper.pairing,weightedPair]
  · simp [Jstd,Paper.pairing,weightedPair,h]

theorem actualPairedWeightSkew (w:Fin m→ℝ):
    (weightedPair (fun i=>(w i:ℂ)))ᵀ= -weightedPair (fun i=>(w i:ℂ)):=by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h:i=j
  · subst j
    cases b <;> cases c <;> simp [weightedPair]
  · simp [weightedPair,h,Ne.symm h]

def weightedGram (W:QRows m r)(w:Fin m→ℝ):QMat r:=Wᴴ*samePairDiagonal w*W

theorem actualWeightedGramPSD (W:QRows m r)(w:Fin m→ℝ)(hw:∀i,0≤w i):
    (weightedGram W w).PosSemidef:=by
  have hD:(samePairDiagonal w).PosSemidef:=Matrix.posSemidef_diagonal_iff.mpr
    (fun p=>Complex.nonneg_iff.mpr ⟨by simpa using hw p.1,by simp⟩)
  unfold weightedGram
  exact hD.conjTranspose_mul_mul_same W

theorem actualGramPairedRead (W:QRows m r)(w:Fin m→ℝ)(hW:QRect W):
    weightedGram W w*Jstd r=(W.map star)ᵀ*weightedPair (fun i=>(w i:ℂ))*(W.map star):=by
  unfold weightedGram
  rw [←actualPairedWeight]
  change Wᴴ*samePairDiagonal w*W*Jstd r=Wᴴ*(samePairDiagonal w*Jstd m)*W.map star
  rw [Matrix.mul_assoc (Wᴴ*samePairDiagonal w) W (Jstd r), hW]
  simp only [Matrix.mul_assoc]

theorem actualWeightedGramQuaternion (W:QRows m r)(w:Fin m→ℝ)
    (hw:∀i,0≤w i)(hW:QRect W):qTransform (weightedGram W w)=weightedGram W w:=by
  let G:=weightedGram W w
  have hG:G.PosSemidef:=actualWeightedGramPSD W w hw
  have hGJ:(G*Jstd r)ᵀ= -(G*Jstd r):=by
    change (weightedGram W w*Jstd r)ᵀ=_
    rw [actualGramPairedRead W w hW, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose,actualPairedWeightSkew]
    simp [Matrix.mul_assoc]
  have hrel:G*Jstd r=Jstd r*G.map star:=by
    have hh:G.map star=Gᵀ:=by
      calc
        _=(Gᴴ)ᵀ:=rfl
        _=Gᵀ:=by rw [hG.isHermitian]
    rw [hh]
    rw [Matrix.transpose_mul,actualJ_transpose,neg_mul,neg_inj] at hGJ
    exact hGJ.symm
  change qTransform G=G
  unfold qTransform
  rw [←hrel,mul_assoc,actualJ_unitary_right,mul_one]

theorem actualWeightedGramModeSum (W:QRows m r)(w:Fin m→ℝ)(hW:QRect W):
    pairedPf (weightedGram W w*Jstd r)=
      (actualKeys (ι:=Fin r) (κ:=Fin m)).sum (modeCoeff (fun i=>(w i:ℂ)) (W.map star)):=by
  rw [actualGramPairedRead W w hW]
  exact actual_modeSum _ _

/-- A whole paired column restriction is quaternionic. No assertion
    about an arbitrary independent complex slot restriction. -/
theorem actualPairedRestrictionRelation (W:QRows m r)(hW:QRect W)(e:Fin r↪Fin m):
    qTransform (restrictedMatrix e W)=restrictedMatrix e W:=by
  have hr:restrictedMatrix e W*Jstd r=Jstd r*(restrictedMatrix e W).map star:=by
    ext ⟨i,b⟩ ⟨j,c⟩
    have hh:=congrFun (congrFun hW (e i,b)) (j,c)
    cases b <;> cases c <;>
      simpa [Jstd,Paper.pairing,restrictedMatrix,Matrix.mul_apply,Fintype.sum_prod_type] using hh
  unfold qTransform
  rw [←hr,mul_assoc,actualJ_unitary_right,mul_one]

theorem actualConjugateQRect (W:QRows m r)(hW:QRect W):QRect (W.map star):=by
  have hh:=congrArg (fun B:QRows m r=>B.map (starRingEnd ℂ)) hW
  change (W*Jstd r).map (starRingEnd ℂ)=(Jstd m*W.map star).map (starRingEnd ℂ) at hh
  simp only [Matrix.map_mul] at hh
  change W.map star*(Jstd r).map star=(Jstd m).map star*(W.map star).map star at hh
  rw [actualJ_real,actualJ_real] at hh
  exact hh

theorem actualWeightedModeCoefficientNonneg (W:QRows m r)(w:Fin m→ℝ)
    (hW:QRect W)(hw:∀i,0≤w i){A:Finset (PIndex m)}
    (hA:A∈actualKeys (ι:=Fin r) (κ:=Fin m)):
    0≤ modeCoeff (fun i=>(w i:ℂ)) (W.map star) A:=by
  obtain ⟨e,_,he⟩:=actual_modeCoeff (fun i=>(w i:ℂ)) (W.map star) hA
  rw [he]
  apply mul_nonneg
  · exact actualQuaternionDetNonneg _ (actualPairedRestrictionRelation _ (actualConjugateQRect W hW) e)
  · exact Finset.prod_nonneg (fun i _=>Complex.nonneg_iff.mpr ⟨by simpa using hw (e i),by simp⟩)

end
end OriginalActualPairedGram432

