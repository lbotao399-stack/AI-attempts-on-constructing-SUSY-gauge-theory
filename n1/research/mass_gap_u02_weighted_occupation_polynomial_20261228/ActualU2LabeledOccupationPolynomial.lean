import XuGap.ActualU2GramPfLabeled
import XuGap.ActualU2SquareCoefficient
import Mathlib.Algebra.MvPolynomial.Eval
namespace XuGap.ActualU2LabeledOccupationPolynomial
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicGramPf ActualU2QuaternionicRowDilation
open ActualU2GramPfWedgeExpansion ActualU2GramPfLabeled ActualU2SquareCoefficient
open MvPolynomial
variable {r s:ℕ}
def occurrenceExponent {I J:Type*} [Fintype I] [DecidableEq J] (f:I→J):J→₀ℕ:=∑ i,Finsupp.single (f i) 1
theorem occurrenceExponent_apply {I J:Type*} [Fintype I] [DecidableEq J] (f:I→J) (j:J):
    occurrenceExponent f j=(Finset.univ.filter fun i=>f i=j).card := by
  simp [occurrenceExponent,Finsupp.finset_sum_apply,Finsupp.single_apply,Finset.sum_boole]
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
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro k hk
    exact h (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩)
theorem selectedRows_noninjective (W:QRows s r) (f:Fin r→Fin s) (h:¬Function.Injective f):
    (selectedRows W f).det=0 := by
  rw [Function.Injective] at h
  push_neg at h
  obtain ⟨a,b,hab,hne⟩:=h
  let i:Fin (r*2):=finProdFinEquiv (a,0)
  let j:Fin (r*2):=finProdFinEquiv (b,0)
  have hij:i≠j:=fun he=>hne (congrArg Prod.fst (finProdFinEquiv.injective he))
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [selectedRows,pairSelected,i,j,hab]
def occupationPoly (W:QRows s r):MvPolynomial (Fin s) ℂ :=
  (C ((r.factorial:ℂ)⁻¹))*∑ f:Fin r→Fin s,monomial (occurrenceExponent f) (selectedRows W f).det
theorem eval_occurrence_monomial {I J:Type*} [Fintype I] [DecidableEq J]
    (f:I→J) (t:J→ℂ) (b:ℂ):
    eval t (monomial (occurrenceExponent f) b)=b*∏ i,t (f i) := by
  classical
  rw [eval_monomial]
  unfold occurrenceExponent
  -- Finsupp.prod turns addition into multiplication, then evaluate the single exponent.
  rw [←Finsupp.prod_finset_sum_index (fun a=>pow_zero (t a)) (fun a b c=>pow_add (t a) b c)]
  simp
theorem occupationPoly_eval (W:QRows s r) (h:qRect W=W) (t:Fin s→ℂ):
    eval t (occupationPoly W)=pairPf (gramWeighted W t*Jstd r) := by
  rw [weighted_gram_pf_labeled W h,occupationPoly,map_mul,eval_C,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [eval_occurrence_monomial,mul_comm]
theorem occupationPoly_support (W:QRows s r) (e:Fin s→₀ℕ)
    (he:¬∃ A:Finset (Fin s),A.card=r ∧ e=subsetExponent A):
    coeff e (occupationPoly W)=0 := by
  unfold occupationPoly
  rw [coeff_C_mul]
  simp only [coeff_sum,coeff_monomial]
  rw [Finset.sum_eq_zero]
  · simp
  · intro f _
    by_cases hf:Function.Injective f
    · have hh:occurrenceExponent f≠e := by
        intro h
        apply he
        refine ⟨Finset.univ.image f,?_,h.symm.trans (occurrenceExponent_injective f hf)⟩
        rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
      simp [hh,Ne.symm hh]
    · rw [selectedRows_noninjective W f hf]
      simp
#print axioms occurrenceExponent_apply
#print axioms occurrenceExponent_injective
#print axioms selectedRows_noninjective
#print axioms eval_occurrence_monomial
#print axioms occupationPoly_eval
#print axioms occupationPoly_support
end
end XuGap.ActualU2LabeledOccupationPolynomial
