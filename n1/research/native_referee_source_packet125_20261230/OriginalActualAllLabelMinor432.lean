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
  simpa only [selectedSquareValue, Complex.star_def] using (Complex.normSq_eq_conj_mul_self (z:=(complexSelected W f).det)).symm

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
