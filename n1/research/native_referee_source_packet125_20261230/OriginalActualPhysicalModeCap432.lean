import OriginalActualAllLabelMinor432

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv U08Rect
noncomputable section
variable {m n r:ℕ}

def physicalModeRows (U:Matrix (Fin m) (PIndex n) ℂ)(e:Fin r↪Fin n):Matrix (Fin m) (PIndex r) ℂ :=
  fun i j=>U i (e j.1,j.2)

def physicalLabelRows (U:Matrix (Fin m) (PIndex n) ℂ)(e:Fin r↪Fin m):Matrix (Fin r) (PIndex n) ℂ :=
  fun i j=>U (e i) j

theorem actualPhysicalLabelModeRows (U:Matrix (Fin m) (PIndex n) ℂ)(e:Fin r↪Fin m)(f:Fin r↪Fin n):
    restrictedMatrix e (physicalDoubledRows (physicalModeRows U f))=
    (physicalDoubledRows (physicalLabelRows U e)).submatrix id (fun j:PIndex r=>(f j.1,j.2)):=by
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> rfl

theorem actualQRectAdjoint (W:QRows m n)(hW:QRect W):QRect Wᴴ:=by
  have h:=congrArg (fun A:QRows m n=>Aᴴ) hW
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,actualJ_adjoint,actualJ_adjoint] at h
  have hmap:(W.map star)ᴴ=Wᵀ:=by ext i j; simp
  rw [hmap,Matrix.neg_mul,Matrix.mul_neg,neg_inj] at h
  have hmap':Wᴴ.map star=Wᵀ:=by ext i j; simp
  unfold QRect
  rw [hmap']
  calc
    Wᴴ*Jstd m=(-(Jstd n*Jstd n))*Wᴴ*Jstd m:=by rw [actualJ_square,neg_neg,Matrix.one_mul]
    _= -(Jstd n*(Jstd n*Wᴴ)*Jstd m):=by rw [Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_assoc (Jstd n)]
    _= -(Jstd n*(Wᵀ*Jstd m)*Jstd m):=by rw [h]
    _=Jstd n*Wᵀ:=by rw [Matrix.mul_assoc,Matrix.mul_assoc Wᵀ,actualJ_square,Matrix.mul_neg,Matrix.mul_one,Matrix.mul_neg,neg_neg]

/-- The actual paired quaternionic row Gram is real, so its complex determinant
coincides with its conjugate. The conjugation in the source Pfaffian is kept
literal in the proof. -/
theorem actualRestrictedDetConjReal (W:QRows m r)(hW:QRect W)(e:Fin r↪Fin m):
     det (restrictedMatrix e (W.map star))=det (restrictedMatrix e W):=by
  have hm:restrictedMatrix e (W.map star)=(restrictedMatrix e W).map star:=rfl
  rw [hm]
  have hdet:((restrictedMatrix e W).map star).det=star (restrictedMatrix e W).det:=by
    rw [←Matrix.det_transpose]
    exact Matrix.det_conjTranspose _
  rw [hdet]
  have hnon:=actualQuaternionDetNonneg _ (actualPairedRestrictionRelation W hW e)
  have him: (restrictedMatrix e W).det.im=0:=(Complex.nonneg_iff.mp hnon).2.symm
  apply Complex.ext
  · simp
  · simp [him]

def selectedLabelAdjoint (U:Matrix (Fin m) (PIndex n) ℂ)(e:Fin r↪Fin m):QRows n r:=
  (physicalDoubledRows (physicalLabelRows U e))ᴴ

/-- Each actual full paired mode coefficient of the selected row-adjoint Gram
is exactly the coefficient occurring in the literal selected-mode all-label
bound. No independent mode mask is introduced. -/
theorem actualSelectedLabelModeCoefficient (U:Matrix (Fin m) (PIndex n) ℂ)(e:Fin r↪Fin m)
    (A:ModeKey n r):
    modeD (selectedLabelAdjoint U e) A.val =
      (pairedLabelCoeff (physicalDoubledRows (physicalModeRows U (modeRepresentative A))) (Finset.univ.image e)).re:=by
  classical
  unfold modeD
  have h:=actualModeRepresentativeCoeff (selectedLabelAdjoint U e) (fun _=>1) A
  rw [actualModeMomentOne,Complex.ofReal_one,mul_one] at h
  rw [h,pairedLabelCoeff_embedding,actualRestrictedDetConjReal _ (actualPhysicalDoubledRows_rect _) e]
  apply congrArg Complex.re
  have hmap:(selectedLabelAdjoint U e).map star=(physicalDoubledRows (physicalLabelRows U e))ᵀ:=by
    ext i j
    simp [selectedLabelAdjoint]
  rw [hmap,←Matrix.det_transpose]
  congr 1

/-- Sum over all actual paired mode embeddings/keys of one quadratic label
coefficient recovers the Pfaffian of the same complete retained row Gram. -/
theorem actualSelectedLabelModeSum (U:Matrix (Fin m) (PIndex n) ℂ)(e:Fin r↪Fin m):
    (∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin n)).attach,
      (pairedLabelCoeff (physicalDoubledRows (physicalModeRows U (modeRepresentative A))) (Finset.univ.image e)).re)=
      (pairedPf (((physicalDoubledRows (physicalLabelRows U e))*(physicalDoubledRows (physicalLabelRows U e))ᴴ)*Jstd r)).re:=by
  classical
  have h:=actualModeMomentWeightedPf (selectedLabelAdjoint U e) (fun _=>1)
    (actualQRectAdjoint _ (actualPhysicalDoubledRows_rect _))
  simp_rw [actualModeMomentOne,mul_one,actualSelectedLabelModeCoefficient] at h
  rw [←h]
  unfold weightedGram selectedLabelAdjoint samePairDiagonal
  rw [Matrix.conjTranspose_conjTranspose]
  have h1:Matrix.diagonal (fun _ : PIndex n=>(1:ℂ))=1:=Matrix.diagonal_one
  simp only [Complex.ofReal_one,h1,Matrix.mul_one]

/-- Original positive spectral absolute-weight insertion, acting on the entire
paired column at once. It commutes with the real symplectic read. -/
def actualScalePhysicalRows (U:Matrix (Fin m) (PIndex n) ℂ)(w:Fin n→ℝ):Matrix (Fin m) (PIndex n) ℂ:=
  fun i j=>U i j*(Real.sqrt (w j.1):ℂ)

theorem actualScaledDoubledRows (U:Matrix (Fin m) (PIndex n) ℂ)(w:Fin n→ℝ):
    physicalDoubledRows (actualScalePhysicalRows U w)=
      physicalDoubledRows U*samePairDiagonal (fun i=>Real.sqrt (w i)):=by
  unfold samePairDiagonal
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [Matrix.mul_diagonal]
  cases b <;> cases c <;> simp [physicalDoubledRows,actualScalePhysicalRows]

theorem actualSpectralDiagonalSquare (w:Fin n→ℝ)(hw:∀i,0≤w i):
    samePairDiagonal (fun i=>Real.sqrt (w i))*samePairDiagonal (fun i=>Real.sqrt (w i))=samePairDiagonal w:=by
  unfold samePairDiagonal
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  rw [←Complex.ofReal_mul,←pow_two,Real.sq_sqrt (hw j.1)]

theorem actualSelectedLabelScaledGram (U:Matrix (Fin m) (PIndex n) ℂ)(e:Fin r↪Fin m)
    (w:Fin n→ℝ)(hw:∀i,0≤w i):
      physicalDoubledRows (physicalLabelRows (actualScalePhysicalRows U w) e)*
       (physicalDoubledRows (physicalLabelRows (actualScalePhysicalRows U w) e))ᴴ=
        weightedGram (selectedLabelAdjoint U e) w:=by
  have hs:physicalLabelRows (actualScalePhysicalRows U w) e=actualScalePhysicalRows (physicalLabelRows U e) w:=rfl
  rw [hs,actualScaledDoubledRows,Matrix.conjTranspose_mul]
  have hD:(samePairDiagonal (fun i=>Real.sqrt (w i)))ᴴ=samePairDiagonal (fun i=>Real.sqrt (w i)):=by
    ext ⟨i,b⟩ ⟨j,c⟩
    by_cases h:(i,b)=(j,c)
    · simp [samePairDiagonal,h]
    · simp [samePairDiagonal,h,Ne.symm h]
  rw [hD]
  unfold weightedGram selectedLabelAdjoint
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _=physicalDoubledRows (physicalLabelRows U e)*(samePairDiagonal (fun i=>Real.sqrt (w i))*samePairDiagonal (fun i=>Real.sqrt (w i)))*(physicalDoubledRows (physicalLabelRows U e))ᴴ:=by
        simp only [Matrix.mul_assoc]
    _=_:=by rw [actualSpectralDiagonalSquare w hw]

/-- The actual `sum I D_I(S)` after the physical |K|^{1/2} row weighting is
naturally the same selected row Gram in the weighted interpolation theorem. -/
theorem actualWeightedSelectedLabelModeSum (U:Matrix (Fin m) (PIndex n) ℂ)(e:Fin r↪Fin m)
    (w:Fin n→ℝ)(hw:∀i,0≤w i):
    (∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin n)).attach,
      (pairedLabelCoeff (physicalDoubledRows (physicalModeRows (actualScalePhysicalRows U w) (modeRepresentative A))) (Finset.univ.image e)).re)=
      (pairedPf (weightedGram (selectedLabelAdjoint U e) w*Jstd r)).re:=by
  rw [actualSelectedLabelModeSum,actualSelectedLabelScaledGram U e w hw]

theorem actualWeightedSelectedLabelInterpolation (U:Matrix (Fin m) (PIndex n) ℂ)(e:Fin r↪Fin m)(w:Fin n→ℝ):
    (pairedPf (weightedGram (selectedLabelAdjoint U e) w*Jstd r)).re^2 ≤
      (pairedPf (weightedGram (selectedLabelAdjoint U e) (fun _=>1)*Jstd r)).re*
      (pairedPf (weightedGram (selectedLabelAdjoint U e) (fun i=>w i^2)*Jstd r)).re:=
  actualWeightedGramMomentInterpolation _ _ (actualQRectAdjoint _ (actualPhysicalDoubledRows_rect _))

end
end OriginalActualPairedGram432
#print axioms OriginalActualPairedGram432.actualQRectAdjoint
#print axioms OriginalActualPairedGram432.actualSelectedLabelModeCoefficient
#print axioms OriginalActualPairedGram432.actualSelectedLabelModeSum

#print axioms OriginalActualPairedGram432.actualScaledDoubledRows
#print axioms OriginalActualPairedGram432.actualSpectralDiagonalSquare
#print axioms OriginalActualPairedGram432.actualSelectedLabelScaledGram
#print axioms OriginalActualPairedGram432.actualWeightedSelectedLabelModeSum
#print axioms OriginalActualPairedGram432.actualWeightedSelectedLabelInterpolation
