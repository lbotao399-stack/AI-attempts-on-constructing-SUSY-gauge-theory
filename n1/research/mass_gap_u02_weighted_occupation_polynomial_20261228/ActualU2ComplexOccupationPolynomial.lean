import XuGap.ActualU2LabeledOccupationPolynomial
import XuGap.ActualU2CauchyBinetLabeled
import XuGap.ActualU2PositivePolynomialIdentity
namespace XuGap.ActualU2ComplexOccupationPolynomial
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicGramPf ActualU2QuaternionicRowDilation
open ActualU2GramPfWedgeExpansion ActualU2GramPfLabeled ActualU2LabeledOccupationPolynomial
open ActualU2CauchyBinetLabeled ActualU2PositivePolynomialIdentity
open MvPolynomial
variable {r s:ℕ}
def complexSelected (W:QRows s r) (f:PairIndex r→PairIndex s):QMat r:=W.submatrix f id
def complexOccupationPoly (W:QRows s r):MvPolynomial (Fin s) ℂ :=
  C (((r*2).factorial:ℂ)⁻¹)*∑ f:PairIndex r→PairIndex s,
    monomial (occurrenceExponent (fun i=>(f i).1)) (star (complexSelected W f).det*(complexSelected W f).det)
theorem weighted_selected_adjoint (W:QRows s r) (t:Fin s→ℂ) (f:PairIndex r→PairIndex s):
    (Wᴴ*weightedPairs t).submatrix id f=(complexSelected W f)ᴴ*Matrix.diagonal (fun i=>t (f i).1) := by
  ext i j
  simp [weightedPairs,complexSelected,Matrix.mul_diagonal,Matrix.submatrix_apply,Matrix.conjTranspose_apply]
theorem complex_occupation_eval (W:QRows s r) (t:Fin s→ℂ):
    eval t (complexOccupationPoly W)=(gramWeighted W t).det := by
  unfold complexOccupationPoly
  rw [map_mul,eval_C,map_sum]
  simp_rw [eval_occurrence_monomial]
  have hh:=determinant_cauchy_binet_labeled (Wᴴ*weightedPairs t) W
  have hcard:Fintype.card (PairIndex r)=r*2:=by simp [PairIndex]
  rw [hcard] at hh
  simp_rw [weighted_selected_adjoint,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_conjTranspose] at hh
  have he:(∑ f:PairIndex r→PairIndex s,
      star (complexSelected W f).det*(complexSelected W f).det*∏ i,t (f i).1)=
      ((r*2).factorial:ℂ)*(gramWeighted W t).det := by
    unfold gramWeighted
    rw [←hh]
    apply Finset.sum_congr rfl
    intro f _
    change _=star (complexSelected W f).det*(∏ i,t (f i).1)*(complexSelected W f).det
    ring
  rw [he,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (r*2)),one_mul]
theorem weighted_gram_psd (W:QRows s r) (t:Fin s→ℝ) (ht:∀ a,0<t a):
    (gramWeighted W (fun a=>(t a:ℂ))).PosSemidef := by
  apply Matrix.PosSemidef.conjTranspose_mul_mul_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ)≤(t i.1:ℂ)
  rw [Complex.nonneg_iff]
  exact ⟨(ht i.1).le,rfl⟩
theorem real_weightedPairs_quaternionic (t:Fin s→ℝ):
    qTransform (weightedPairs (fun a=>(t a:ℂ)))=weightedPairs (fun a=>(t a:ℂ)) := by
  unfold qTransform weightedPairs
  have hr:((Matrix.diagonal (fun i:PairIndex s=>(t i.1:ℂ))).map star)=
      Matrix.diagonal (fun i:PairIndex s=>(t i.1:ℂ)) := by ext i j; by_cases h:i=j <;> simp [Matrix.diagonal_apply,h]
  rw [hr]
  have hc:Jstd s*Matrix.diagonal (fun i:PairIndex s=>(t i.1:ℂ))=
      Matrix.diagonal (fun i:PairIndex s=>(t i.1:ℂ))*Jstd s := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h:i.1=j.1
    · rw [h,mul_comm]
    · simp [Jstd,pairMatrix,h]
  rw [hc,mul_assoc,Jstd_unitary_right,mul_one]
theorem weighted_gram_quaternionic (W:QRows s r) (h:qRect W=W) (t:Fin s→ℝ):
    qTransform (gramWeighted W (fun a=>(t a:ℂ)))=gramWeighted W (fun a=>(t a:ℂ)) := by
  change qRect (Wᴴ*weightedPairs (fun a=>(t a:ℂ))*W)=_
  rw [qRect_mul,qRect_mul,qRect_adjoint,h]
  change Wᴴ*qTransform (weightedPairs (fun a=>(t a:ℂ)))*W=_
  rw [real_weightedPairs_quaternionic]
  rfl
theorem occupation_polynomial_square (W:QRows s r) (h:qRect W=W):
    occupationPoly W^2=complexOccupationPoly W := by
  apply positive_eval_eq
  intro t ht
  rw [map_pow,occupationPoly_eval W h,complex_occupation_eval]
  exact quaternionic_gram_pf_square (gramWeighted W (fun a=>(t a:ℂ))) (weighted_gram_psd W t ht) (weighted_gram_quaternionic W h t)
#print axioms weighted_selected_adjoint
#print axioms complex_occupation_eval
#print axioms weighted_gram_psd
#print axioms real_weightedPairs_quaternionic
#print axioms weighted_gram_quaternionic
#print axioms occupation_polynomial_square
end
end XuGap.ActualU2ComplexOccupationPolynomial
