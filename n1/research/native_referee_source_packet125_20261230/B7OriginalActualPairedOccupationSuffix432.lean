import B7OriginalActualOccupationPoly432

open Matrix Equiv
open scoped BigOperators
noncomputable section

set_option linter.unusedSectionVars false
namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix Equiv U08Rect MvPolynomial
open XuGap.ActualU2SquareCoefficient XuGap.ActualU2CauchyBinetLabeled XuGap.ActualU2PositivePolynomialIdentity
noncomputable section
def occurrenceExponent {I J:Type*} [Fintype I] [DecidableEq J] (f:I→J):J→₀ℕ:=∑ i,Finsupp.single (f i) 1
theorem occurrenceExponent_apply {I J:Type*} [Fintype I] [DecidableEq J] (f:I→J) (j:J):
    occurrenceExponent f j=(Finset.univ.filter fun i=>f i=j).card := by
  simp [occurrenceExponent,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_boole]
theorem occurrenceExponent_injective {I J:Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (f:I→J) (hf:Function.Injective f):
    occurrenceExponent f=subsetExponent (Finset.univ.image f) := by
  classical
  ext j
  rw [occurrenceExponent_apply,subsetExponent_apply]
  by_cases h:j∈Finset.univ.image f
  · simp only [h,if_true]
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
    have he:Finset.univ.filter (fun k=>f k=j)={i} := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro hk
        exact hf (hk.trans hi.symm)
      · intro hk
        subst k
        exact hi
    rw [he,Finset.card_singleton]
  · simp only [h,if_false]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact h (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩)
theorem eval_occurrence_monomial {I J:Type*} [Fintype I] [DecidableEq J]
    (f:I→J) (t:J→ℂ) (b:ℂ):
    eval t (monomial (occurrenceExponent f) b)=b*∏ i,t (f i) := by
  classical
  rw [eval_monomial]
  unfold occurrenceExponent
  -- Finsupp.prod turns addition into multiplication, then evaluate the single exponent.
  rw [←Finsupp.prod_finsetSum_index (fun a=>pow_zero (t a)) (fun a b c=>pow_add (t a) b c)]
  simp

variable {m r:ℕ}
def pairedOccupation (W:QRows m r):MvPolynomial (Fin m) ℂ:=
  ∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin m)).attach,
    monomial (occurrenceExponent (modeRepresentative A)) (modeCoeff (fun _=>1) (W.map star) A.val)

theorem pairedOccupation_eval (W:QRows m r)(hW:QRect W)(w:Fin m→ℝ):
    eval (fun i=>(w i:ℂ)) (pairedOccupation W)=pairedPf (weightedGram W w*Jstd r):=by
  unfold pairedOccupation
  rw [map_sum, actualWeightedGramModeSum W w hW]
  conv_rhs => rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro A _
  rw [eval_occurrence_monomial,actualModeRepresentativeCoeff W w A]
  have hh:=actualModeRepresentativeCoeff W (fun _=>1) A
  rw [actualModeMomentOne,Complex.ofReal_one,mul_one] at hh
  rw [hh]
  unfold modeMoment
  push_cast
  rfl

def complexSelected (W:QRows m r) (f:PIndex r→PIndex m):QMat r:=W.submatrix f id

def complexOccupation (W:QRows m r):MvPolynomial (Fin m) ℂ:=
  C (((r*2).factorial:ℂ)⁻¹)*∑ f:PIndex r→PIndex m,
    monomial (occurrenceExponent (fun i=>(f i).1)) (star (complexSelected W f).det*(complexSelected W f).det)

theorem weighted_selected_adjoint (W:QRows m r) (w:Fin m→ℝ) (f:PIndex r→PIndex m):
    (Wᴴ*samePairDiagonal w).submatrix id f=(complexSelected W f)ᴴ*Matrix.diagonal (fun i=>(w (f i).1:ℂ)) := by
  ext i j
  simp [samePairDiagonal,complexSelected,Matrix.mul_diagonal,Matrix.submatrix_apply,Matrix.conjTranspose_apply]

theorem complexOccupation_eval (W:QRows m r) (w:Fin m→ℝ):
    eval (fun i=>(w i:ℂ)) (complexOccupation W)=(weightedGram W w).det := by
  unfold complexOccupation
  rw [map_mul,eval_C,map_sum]
  simp_rw [eval_occurrence_monomial]
  have hh:=determinant_cauchy_binet_labeled (Wᴴ*samePairDiagonal w) W
  have hcard:Fintype.card (PIndex r)=r*2:=by simp [PIndex]
  rw [hcard] at hh
  simp_rw [weighted_selected_adjoint,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_conjTranspose] at hh
  have he:(∑ f:PIndex r→PIndex m,
      star (complexSelected W f).det*(complexSelected W f).det*∏ i,(w (f i).1:ℂ))=
      ((r*2).factorial:ℂ)*(weightedGram W w).det := by
    unfold weightedGram
    rw [←hh]
    apply Finset.sum_congr rfl
    intro f _
    change _=star (complexSelected W f).det*(∏ i,(w (f i).1:ℂ))*(complexSelected W f).det
    ring
  rw [he,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (r*2)),one_mul]

theorem actualOccupationSquare (W:QRows m r)(hW:QRect W):pairedOccupation W^2=complexOccupation W:=by
  apply positive_eval_eq
  intro t ht
  rw [map_pow,pairedOccupation_eval W hW,complexOccupation_eval]
  exact actualHermitianPairedGramSquare _ (actualWeightedGramPSD W t (fun i=>(ht i).le))
    (actualWeightedGramQuaternion W t (fun i=>(ht i).le) hW)

end
end OriginalActualPairedGram432
#print axioms OriginalActualPairedGram432.pairedOccupation_eval
#print axioms OriginalActualPairedGram432.complexOccupation_eval
#print axioms OriginalActualPairedGram432.actualOccupationSquare
