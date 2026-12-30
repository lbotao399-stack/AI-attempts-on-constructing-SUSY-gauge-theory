import B7OriginalActualWeightedMoment432

open Matrix Equiv
open scoped BigOperators
noncomputable section

set_option linter.unusedSectionVars false
namespace XuGap.ActualU2SquareCoefficient
noncomputable section
open scoped BigOperators
open Finset
variable {I:Type*} [Fintype I] [DecidableEq I]
def subsetExponent (A:Finset I):I→₀ℕ:=∑ i∈A,Finsupp.single i 1
theorem subsetExponent_apply (A:Finset I) (i:I):subsetExponent A i=if i∈A then 1 else 0 := by
  simp [subsetExponent,Finsupp.finsetSum_apply,Finsupp.single_apply]
theorem complement_exponent (A B:Finset I):
    subsetExponent A+subsetExponent B=subsetExponent univ ↔ B=univ\A := by
  constructor
  · intro h
    ext i
    have hh:=congrArg (fun z:I→₀ℕ=>z i) h
    change (subsetExponent A+subsetExponent B) i=subsetExponent univ i at hh
    rw [Finsupp.add_apply,subsetExponent_apply,subsetExponent_apply,subsetExponent_apply] at hh
    simp only [Finset.mem_univ,if_true] at hh
    by_cases ha:i∈A <;> by_cases hb:i∈B <;> simp [ha,hb] at *
  · intro h
    subst B
    ext i
    rw [Finsupp.add_apply,subsetExponent_apply,subsetExponent_apply,subsetExponent_apply]
    by_cases ha:i∈A <;> simp [ha]
def pairedPolynomial (P:Finset I→ℂ):MvPolynomial I ℂ :=
  ∑ A:Finset I,MvPolynomial.monomial (subsetExponent A) (P A)
theorem square_full_coefficient (P:Finset I→ℂ):
    MvPolynomial.coeff (subsetExponent (univ:Finset I)) (pairedPolynomial P^2)=
      ∑ A:Finset I,P A*P (univ\A) := by
  rw [pow_two]
  unfold pairedPolynomial
  simp only [Finset.sum_mul,Finset.mul_sum,MvPolynomial.monomial_mul,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_eq_single (univ\A)]
  · have he:subsetExponent A+subsetExponent (univ\A)=subsetExponent univ := (complement_exponent _ _).mpr rfl
    rw [add_comm] at he
    simp [he,mul_comm]
  · intro B _ hB
    have hn:subsetExponent A+subsetExponent B≠subsetExponent univ:=fun h=>hB ((complement_exponent _ _).mp h)
    have hn' : subsetExponent B+subsetExponent A≠subsetExponent univ:=by rw [add_comm]; exact hn
    simp [hn']
  · simp
end
end XuGap.ActualU2SquareCoefficient

namespace XuGap.ActualU2CauchyBinetLabeled
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm Finset
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J]
theorem determinant_rectangular_expand (A:Matrix I J ℂ) (B:Matrix J I ℂ):
    (A*B).det=∑ f:I→J,(A.submatrix id f).det * ∏ i,B (f i) i := by
  classical
  calc
    _ = ∑ f:I→J,∑ σ:Perm I,((sign σ:ℤ):ℂ)*∏ i,A (σ i) (f i)*B (f i) i := by
      simp only [Matrix.det_apply',Matrix.mul_apply,Finset.prod_univ_sum,Finset.mul_sum,Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Matrix.det_apply',Matrix.submatrix_apply,id_eq,Finset.sum_mul,Finset.prod_mul_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      ring
theorem determinant_cauchy_binet_labeled (A:Matrix I J ℂ) (B:Matrix J I ℂ):
    (∑ f:I→J,(A.submatrix id f).det*(B.submatrix f id).det)=
      ((Fintype.card I).factorial:ℂ)*(A*B).det := by
  classical
  simp only [Matrix.det_apply' (B.submatrix _ _),Matrix.submatrix_apply,id_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (σ:Perm I):
      (∑ f:I→J,(A.submatrix id f).det*(((sign σ:ℤ):ℂ)*∏ i,B (f (σ i)) i))=(A*B).det := by
    rw [determinant_rectangular_expand]
    let e:(I→J)≃(I→J):=Equiv.piCongrLeft' (fun _=>J) σ.symm
    apply Fintype.sum_equiv e
    intro f
    have he: ∀ i,e f i=f (σ i) := by intro i; rfl
    have hdet:(A.submatrix id (e f)).det=((sign σ:ℤ):ℂ)*(A.submatrix id f).det := by
      have hA:A.submatrix id (e f)=(A.submatrix id f).submatrix id σ := by ext i j; simp [Matrix.submatrix_apply,he]
      rw [hA,Matrix.det_permute']
    rw [hdet]
    simp only [he]
    ring
  rw [show (∑ σ:Perm I,∑ f:I→J,(A.submatrix id f).det*(((sign σ:ℤ):ℂ)*∏ i,B (f (σ i)) i))=
      ∑ _ : Perm I,(A*B).det from Finset.sum_congr rfl (fun σ _=>hs σ)]
  simp [Fintype.card_perm,nsmul_eq_mul]
end
end XuGap.ActualU2CauchyBinetLabeled

namespace XuGap.ActualU2PositivePolynomialIdentity
noncomputable section
open MvPolynomial
theorem positive_eval_zero {n:ℕ} (P:MvPolynomial (Fin n) ℂ)
    (h:∀ x:Fin n→ℝ,(∀ i,0<x i)→eval (fun i=>(x i:ℂ)) P=0):P=0 := by
  induction n with
  | zero =>
    apply (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).injective
    rw [RingEquiv.map_zero]
    obtain ⟨a,rfl⟩:=(MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).symm.surjective P
    simp only [RingEquiv.apply_symm_apply]
    have hh:=h finZeroElim (fun i=>Fin.elim0 i)
    simpa using hh
  | succ n ih =>
    apply (finSuccEquiv ℂ n).injective
    rw [map_zero]
    letI : Infinite ℂ := Infinite.of_injective Complex.ofReal Complex.ofReal_injective
    letI : Infinite (MvPolynomial (Fin n) ℂ) := Infinite.of_injective MvPolynomial.C (MvPolynomial.C_injective _ _)
    apply Polynomial.funext
    intro q
    rw [Polynomial.eval_zero]
    apply ih
    intro x hx
    let E:=eval (fun i=>(x i:ℂ))
    let R:Polynomial ℂ:=(finSuccEquiv ℂ n P).map E
    have hR:R=0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply ((Set.Ioi_infinite (0:ℝ)).image Complex.ofReal_injective.injOn).mono
      intro z hz
      obtain ⟨a,ha,rfl⟩:=hz
      change R.eval (a:ℂ)=0
      have hh:=eval_polynomial_eval_finSuccEquiv (x:=fun i=>(x i:ℂ)) P (C (a:ℂ))
      have he:eval (Fin.cases (a:ℂ) (fun i=>(x i:ℂ))) P=0 := by
        let y:Fin (n+1)→ℝ:=Fin.cons a x
        have hfun:Fin.cases (a:ℂ) (fun i=>(x i:ℂ))=fun i=>(y i:ℂ) := by
          funext i; refine Fin.cases rfl (fun j=>rfl) i
        rw [hfun]
        exact h y (by intro i; refine Fin.cases ha hx i)
      simp only [eval_C] at hh
      have hz:E (Polynomial.eval (C (a:ℂ)) (finSuccEquiv ℂ n P))=0 := by
        simpa [E] using hh.trans he
      unfold R
      rw [Polynomial.eval_map]
      change Polynomial.eval₂ E (a:ℂ) (finSuccEquiv ℂ n P)=0
      have hq:E (C (a:ℂ))=(a:ℂ):=eval_C _
      rw [←hq,Polynomial.eval₂_at_apply]
      exact hz
    have hh:=congrArg (Polynomial.eval (E q)) hR
    rw [Polynomial.eval_zero] at hh
    change E (Polynomial.eval q (finSuccEquiv ℂ n P))=0
    rw [←Polynomial.eval₂_at_apply E q,Polynomial.eval₂_eq_eval_map]
    exact hh
theorem positive_eval_eq {n:ℕ} (P Q:MvPolynomial (Fin n) ℂ)
    (h:∀ x:Fin n→ℝ,(∀ i,0<x i)→eval (fun i=>(x i:ℂ)) P=eval (fun i=>(x i:ℂ)) Q):
    P=Q := by
  apply sub_eq_zero.mp
  apply positive_eval_zero
  intro x hx
  rw [map_sub,h x hx,sub_self]
end
end XuGap.ActualU2PositivePolynomialIdentity

