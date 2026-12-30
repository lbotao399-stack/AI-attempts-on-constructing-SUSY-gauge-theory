21:58 UTC after first strict exit2, exact revised source files of initial all-label module and following mode cap. Both currently unpassed; queue46807 compiling first. First source mathematical theorem statements unchanged, syntax/tactic fixes only; second adjusts Complex imaginary zero orientation to observed Lean API. See previous failed log in `B7-all-label-mode432-strict-split-import-drafts-dec30.md`.

32051a9c4c0139c007c156020134d170ac97d182c82444c171f1df20340cb04c  b1-native432/OriginalActualAllLabelMinor432.lean
import B7OriginalActualPairedOccupationSuffix432

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix Equiv U08Rect MvPolynomial
open XuGap.ActualU2SquareCoefficient
noncomputable section
variable {m r:ℕ}

abbrev ModeKey (m r:ℕ):= {A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}

def pairedSubsetKey (A:ModeKey m r):Finset (Fin m):=Finset.univ.image (modeRepresentative A)

theorem pairedSubsetKey_card (A:ModeKey m r):(pairedSubsetKey A).card=r:=by
  classical
  unfold pairedSubsetKey
  rw [Finset.card_image_of_injective _ (modeRepresentative A).injective]
  simp

def pairedLabelCoeff (W:QRows m r)(S:Finset (Fin m)):ℂ:=
  ∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin m)).attach,
    if pairedSubsetKey A=S then modeCoeff (fun _=>1) (W.map star) A.val else 0

theorem pairedLabelCoeff_nonneg (W:QRows m r)(hW:QRect W)(S:Finset (Fin m)):
    0≤pairedLabelCoeff W S:=by
  classical
  unfold pairedLabelCoeff
  apply Finset.sum_nonneg
  intro A _
  split_ifs
  · simpa using actualWeightedModeCoefficientNonneg W (fun _=>1) hW (fun _=>zero_le_one) A.property
  · exact le_rfl

theorem pairedLabelCoeff_card (W:QRows m r)(S:Finset (Fin m))(hS:S.card≠r):
    pairedLabelCoeff W S=0:=by
  classical
  unfold pairedLabelCoeff
  apply Finset.sum_eq_zero
  intro A _
  have h:pairedSubsetKey A≠S:=fun h=>hS (h ▸ pairedSubsetKey_card A)
  simp [h]

theorem actualOccurrenceExponentA (A:ModeKey m r):
    occurrenceExponent (modeRepresentative A)=subsetExponent (pairedSubsetKey A):=
  occurrenceExponent_injective (modeRepresentative A) (modeRepresentative A).injective

theorem actualPairedOccupationLabels (W:QRows m r):
    pairedOccupation W=pairedPolynomial (pairedLabelCoeff W):=by
  classical
  unfold pairedOccupation pairedPolynomial pairedLabelCoeff
  simp_rw [actualOccurrenceExponentA]
  simp only [map_sum]
  simp_rw [apply_ite, map_zero]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_eq_single (pairedSubsetKey A)]
  · simp
  · intro S _ hS
    simp [Ne.symm hS]
  · simp

theorem actualComplementarySquareCoeff (W:QRows m r)(hW:QRect W):
    coeff (subsetExponent (Finset.univ:Finset (Fin m))) (complexOccupation W)=
      ∑ S:Finset (Fin m),pairedLabelCoeff W S*pairedLabelCoeff W (Finset.univ\S):=by
  rw [←actualOccupationSquare W hW,actualPairedOccupationLabels,square_full_coefficient]

def selectedSquareValue (W:QRows m r)(f:PIndex r→PIndex m):ℝ:=Complex.normSq (complexSelected W f).det

theorem selectedSquareValue_nonneg (W:QRows m r)(f:PIndex r→PIndex m): 0 ≤ selectedSquareValue W f:=Complex.normSq_nonneg _

theorem selectedSquareValue_coe (W:QRows m r)(f:PIndex r→PIndex m):
    star (complexSelected W f).det*(complexSelected W f).det=(selectedSquareValue W f:ℂ):=by
  simpa only [selectedSquareValue] using (Complex.normSq_eq_conj_mul_self (z:=(complexSelected W f).det)).symm

theorem actualComplexFullCoeff (W:QRows m r):
    coeff (subsetExponent (Finset.univ:Finset (Fin m))) (complexOccupation W)=
      (((r*2).factorial:ℂ)⁻¹)*
       ∑ f:PIndex r→PIndex m,if occurrenceExponent (fun i=>(f i).1)=subsetExponent (Finset.univ:Finset (Fin m))
         then (selectedSquareValue W f:ℂ) else 0:=by
  classical
  unfold complexOccupation
  simp only [coeff_C_mul, coeff_sum, coeff_monomial, selectedSquareValue_coe]

theorem actualSelectedAllLabelMinor (W:QRows m r)(hW:QRect W)(f:PIndex r→PIndex m)
    (hf:occurrenceExponent (fun i=>(f i).1)=subsetExponent (Finset.univ:Finset (Fin m))):
    selectedSquareValue W f ≤ ((r*2).factorial:ℝ)*
       ∑ S:Finset (Fin m),(pairedLabelCoeff W S).re*(pairedLabelCoeff W (Finset.univ\S)).re:=by
  classical
  have he:=actualComplementarySquareCoeff W hW
  rw [actualComplexFullCoeff] at he
  have hm:(0:ℂ)≠((r*2).factorial:ℂ):=by exact_mod_cast (Nat.factorial_ne_zero (r*2)).symm
  have he':(∑ g:PIndex r→PIndex m,if occurrenceExponent (fun i=>(g i).1)=subsetExponent (Finset.univ:Finset (Fin m))
      then (selectedSquareValue W g:ℂ) else 0)=((r*2).factorial:ℂ)*
      ∑ S:Finset (Fin m),pairedLabelCoeff W S*pairedLabelCoeff W (Finset.univ\S):=by
    rw [←he,←mul_assoc,mul_inv_cancel₀ hm.symm,one_mul]
  have hi:∀ S:Finset (Fin m),(pairedLabelCoeff W S).im=0:=fun S=>(Complex.nonneg_iff.mp (pairedLabelCoeff_nonneg W hW S)).2.symm
  have hre:=congrArg Complex.re he'
  simp only [Complex.re_sum, Complex.mul_re,Complex.natCast_re,Complex.natCast_im,hi,mul_zero,zero_mul,sub_zero] at hre
  have hl:(∑ g:PIndex r→PIndex m,(if occurrenceExponent (fun i=>(g i).1)=subsetExponent (Finset.univ:Finset (Fin m))
      then (selectedSquareValue W g:ℂ) else 0).re)=
      ∑ g:PIndex r→PIndex m,if occurrenceExponent (fun i=>(g i).1)=subsetExponent (Finset.univ:Finset (Fin m))
        then selectedSquareValue W g else 0:=by
    apply Finset.sum_congr rfl
    intro g _
    split_ifs <;> simp
  rw [hl] at hre
  rw [←hre]
  have hle:=Finset.single_le_sum (f:=fun g:PIndex r→PIndex m=>if occurrenceExponent (fun i=>(g i).1)=subsetExponent (Finset.univ:Finset (Fin m))
       then selectedSquareValue W g else 0) (fun g _=>by split_ifs; exact selectedSquareValue_nonneg W g; exact le_rfl) (Finset.mem_univ f)
  simpa only [hf,if_true] using hle

theorem actualPairedSubsetKey_mem (A:ModeKey m r)(i:Fin m)(b:Bool):
    (i,b)∈A.val ↔ i∈pairedSubsetKey A:=by
  classical
  rw [actualModeRepresentativeKey A]
  simp only [embeddingKey,modeKey,pairedSubsetKey,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨j,c⟩,h⟩
    exact ⟨j,congrArg Prod.fst h⟩
  · rintro ⟨j,h⟩
    exact ⟨(j,b),Prod.ext h rfl⟩

theorem actualPairedSubsetKey_injective:Function.Injective (pairedSubsetKey (m:=m) (r:=r)):=by
  intro A B h
  apply Subtype.ext
  ext ⟨i,b⟩
  rw [actualPairedSubsetKey_mem A,actualPairedSubsetKey_mem B,h]

def keyOfEmbedding (e:Fin r↪Fin m):ModeKey m r:=
  ⟨embeddingKey e,by
    classical
    unfold actualKeys
    refine Finset.mem_image.mpr ⟨fun p => (e p.1,p.2),?_,rfl⟩
    simp only [validChoices,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro p q h
      exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun x:PIndex m=>x.2) h)
    · intro i
      trivial⟩

theorem keyOfEmbedding_labels (e:Fin r↪Fin m):
    pairedSubsetKey (keyOfEmbedding e)=Finset.univ.image e:=by
  classical
  ext i
  rw [←actualPairedSubsetKey_mem (keyOfEmbedding e) i false]
  change (i,false)∈embeddingKey e ↔ _
  simp only [embeddingKey,modeKey,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨j,b⟩,h⟩
    exact ⟨j,congrArg Prod.fst h⟩
  · rintro ⟨j,h⟩
    exact ⟨(j,false),Prod.ext h rfl⟩

theorem pairedLabelCoeff_embedding (W:QRows m r)(e:Fin r↪Fin m):
    pairedLabelCoeff W (Finset.univ.image e)=det (restrictedMatrix e (W.map star)):=by
  classical
  unfold pairedLabelCoeff
  rw [Finset.sum_eq_single (keyOfEmbedding e)]
  · rw [keyOfEmbedding_labels,if_pos rfl]
    change modeCoeff (fun _=>1) (W.map star) (embeddingKey e)=_
    rw [modeCoeff,←modeFiber_key]
    simp only [fiberTerm]
    rw [normalized_modeFiber_coeff]
    simp
  · intro A _ hA
    have hn:pairedSubsetKey A≠Finset.univ.image e:=fun h=>hA (actualPairedSubsetKey_injective (h.trans (keyOfEmbedding_labels e).symm))
    simp [hn]
  · simp

theorem pairedLabelCoeff_actualGram (W:QRows m r)(hW:QRect W)(e:Fin r↪Fin m):
    pairedLabelCoeff W (Finset.univ.image e)=
       pairedPf (((restrictedMatrix e W)ᴴ*restrictedMatrix e W)*Jstd r):=by
  rw [pairedLabelCoeff_embedding,actualPairedCompleteMinor _ (actualPairedRestrictionRelation W hW e)]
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

/-- Actual selected physical row and its symplectic conjugate partner.  The
same label weight is attached to both rows. -/
def physicalDoubledRows (U : Matrix (Fin m) (PIndex r) ℂ):QRows m r:=
  fun i j=> if i.2 then (if j.2 then star (U i.1 (j.1,false)) else -star (U i.1 (j.1,true))) else U i.1 j

theorem actualPhysicalDoubledRows_rect (U:Matrix (Fin m) (PIndex r) ℂ):QRect (physicalDoubledRows U):=by
  unfold QRect
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> simp [physicalDoubledRows,Jstd,Paper.pairing,Matrix.mul_apply,Fintype.sum_prod_type]

/-- The selector takes exactly the original row of each literal label, in
its fixed ordering. Its exponent contains each label once.  No quotient of
complex orientation multiplicities is necessary in the upper bound. -/
theorem actualPhysicalLiteralMinor (U:Matrix (Fin (r*2)) (PIndex r) ℂ)(e:PIndex r≃Fin (r*2)):
    Complex.normSq (U.submatrix e id).det ≤ ((r*2).factorial:ℝ)*
      ∑ S:Finset (Fin (r*2)), (pairedLabelCoeff (physicalDoubledRows U) S).re*
        (pairedLabelCoeff (physicalDoubledRows U) (Finset.univ\S)).re:=by
  classical
  let f:PIndex r→PIndex (r*2):=fun p=>(e p,false)
  have he:occurrenceExponent (fun p=>(f p).1)=subsetExponent (Finset.univ:Finset (Fin (r*2))) :=by
    change occurrenceExponent e=_
    rw [occurrenceExponent_injective e e.injective]
    congr 1
    ext j
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      exact Finset.mem_image.mpr ⟨e.symm j,Finset.mem_univ _,e.apply_symm_apply _⟩
  have h:=actualSelectedAllLabelMinor (physicalDoubledRows U) (actualPhysicalDoubledRows_rect U) f he
  have hsel:complexSelected (physicalDoubledRows U) f=U.submatrix e id:=by
    ext i j
    simp [complexSelected,physicalDoubledRows,f]
  rwa [selectedSquareValue,hsel] at h

end
end OriginalActualPairedGram432
#print axioms OriginalActualPairedGram432.pairedLabelCoeff_nonneg
#print axioms OriginalActualPairedGram432.pairedLabelCoeff_card
#print axioms OriginalActualPairedGram432.actualPairedOccupationLabels
#print axioms OriginalActualPairedGram432.actualComplementarySquareCoeff
#print axioms OriginalActualPairedGram432.actualComplexFullCoeff
#print axioms OriginalActualPairedGram432.actualSelectedAllLabelMinor

#print axioms OriginalActualPairedGram432.actualPhysicalDoubledRows_rect
#print axioms OriginalActualPairedGram432.actualPhysicalLiteralMinor

#print axioms OriginalActualPairedGram432.actualPairedSubsetKey_mem
#print axioms OriginalActualPairedGram432.actualPairedSubsetKey_injective
#print axioms OriginalActualPairedGram432.pairedLabelCoeff_embedding
#print axioms OriginalActualPairedGram432.pairedLabelCoeff_actualGram
2289607e2342097106545b5fb5a0d52224f53930d9b989c32fce00737141ebf0  b1-native432/OriginalActualPhysicalModeCap432.lean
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
  rw [actualPhysicalLabelModeRows]
  ext i j
  rfl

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
  simpa only [Complex.ofReal_one,h1,Matrix.mul_one]

/-- Original positive spectral absolute-weight insertion, acting on the entire
paired column at once. It commutes with the real symplectic read. -/
def actualScalePhysicalRows (U:Matrix (Fin m) (PIndex n) ℂ)(w:Fin n→ℝ):Matrix (Fin m) (PIndex n) ℂ:=
  fun i j=>U i j*(Real.sqrt (w j.1):ℂ)

theorem actualScaledDoubledRows (U:Matrix (Fin m) (PIndex n) ℂ)(w:Fin n→ℝ):
    physicalDoubledRows (actualScalePhysicalRows U w)=
      physicalDoubledRows U*samePairDiagonal (fun i=>Real.sqrt (w i)):=by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [Matrix.mul_diagonal]
  cases b <;> cases c <;> simp [physicalDoubledRows,actualScalePhysicalRows,samePairDiagonal]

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

21:59 second strict attempt exit2 only remaining error at selectedSquareValue_coe, Lean `star` not definitionally `starRingEnd ℂ`. All other previous errors cleared and pairedLabelCoeff_embedding/actualGram now clean axioms (still no module PASS). Exact Mathlib Complex.star_def lemma located Data/Complex/Basic.lean line499. One-line patch `simpa only [selectedSquareValue, Complex.star_def] using ...`; revised source sha7be82a521a0a1add527ac6dcd906168be2a34dd6656acec0edce5d7cf92cf46b, strict que