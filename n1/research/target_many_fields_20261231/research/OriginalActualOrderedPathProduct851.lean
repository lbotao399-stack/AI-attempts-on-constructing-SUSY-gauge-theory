import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Exact finite independent path choices in a literal ordered word.
Unlike a commutative product identity, this preserves the original
order of noncommuting open exterior factors. The only independence
is the finite per-occurrence path-index choice, not physical gauge
variables. Mismatched decoration assignments receive zero before the
signed sum. -/
namespace XuGap.ActualOrderedPathProduct851
noncomputable section
open scoped BigOperators
variable {A:Type*}[Semiring A]

def actualOrderedProduct : ∀ n:ℕ,(Fin n→A)→A
  | 0,_=>1
  | n+1,f=>f 0*actualOrderedProduct n (fun i=>f i.succ)

theorem actualOrderedProductSum (n:ℕ) (T:Fin n→Type*) [∀ i,Fintype (T i)]
    (v:∀ i,T i→A):
    (∑ d:∀ i,T i,actualOrderedProduct n (fun i=>v i (d i)))=
      actualOrderedProduct n (fun i=>∑ d:T i,v i d):=by
  induction n with
  | zero=>
    simp [actualOrderedProduct]
  | succ n ih=>
    classical
    let e:=Fin.consEquiv T
    have he : (∑ d:∀ i,T i,actualOrderedProduct (n+1) (fun i=>v i (d i))) =
        ∑ t:T 0 × (∀ i:Fin n,T i.succ),
          actualOrderedProduct (n+1) (fun i=>v i ((e t) i)):=by
      exact Fintype.sum_equiv e.symm _ _ (fun d=>by simp)
    rw [he,Fintype.sum_prod_type]
    simp only [actualOrderedProduct,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    simp_rw [←Finset.mul_sum,ih]
    rw [←Finset.sum_mul]

/-- Actual support masks are per occurrence, and one false path
test annihilates the whole assigned term before the signed sum. -/
theorem actualOrderedProductZero (n:ℕ)(v:Fin n→A)(i:Fin n)(h:v i=0):
    actualOrderedProduct n v=0:=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    cases i using Fin.cases with
    | zero=>simp [actualOrderedProduct,h]
    | succ j=>
      have hh:=ih (fun k=>v k.succ) j h
      simp only [actualOrderedProduct,hh,mul_zero]

theorem actualOrderedMaskedProduct (n:ℕ)(v:Fin n→A)(test:Fin n→Prop):
    letI:DecidablePred test:=Classical.decPred test
    actualOrderedProduct n (fun i=>if test i then v i else 0)=
      if ∀ i,test i then actualOrderedProduct n v else 0:=by
  classical
  by_cases h:∀ i,test i
  · simp [h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi⟩:=h
    exact actualOrderedProductZero n _ i (if_neg hi)

end
end XuGap.ActualOrderedPathProduct851
#print axioms XuGap.ActualOrderedPathProduct851.actualOrderedProductSum
#print axioms XuGap.ActualOrderedPathProduct851.actualOrderedProductZero
#print axioms XuGap.ActualOrderedPathProduct851.actualOrderedMaskedProduct
