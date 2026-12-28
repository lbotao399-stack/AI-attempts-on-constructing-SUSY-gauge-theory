import XuGap.ActualU2ExteriorGaussianExpansion
namespace XuGap.ActualU2GaussianProductRead
noncomputable section
open scoped Matrix BigOperators
open ActualU2ExteriorBerezin ActualU2BerezinAnnihilation ActualU2ExteriorGaussianExpansion ActualU2OrderedSourceCongruence
open ActualFiniteSU2OverlapU01
def choiceEquiv (N k r:ℕ) :
    ((Fin k→Fin N) × (Fin r→Fin N×Fin N)) ≃ (Fin (k+r*2)→Fin N) where
  toFun g:=Fin.append g.1 (choicePair g.2)
  invFun g:=(fun j=>g (wordSlots k r (.inl j)),fun j=>(g (wordSlots k r (.inr (j,0))),g (wordSlots k r (.inr (j,1)))))
  left_inv g:=by
    apply Prod.ext
    · funext j
      change Fin.append g.1 (choicePair g.2) (wordSlots k r (.inl j))=_
      rw [show wordSlots k r (.inl j)=Fin.castAdd (r*2) j from rfl,Fin.append_left]
    · funext j
      apply Prod.ext
      · change Fin.append g.1 (choicePair g.2) (wordSlots k r (.inr (j,0)))=_
        rw [show wordSlots k r (.inr (j,0))=Fin.natAdd k (finProdFinEquiv (j,0)) from rfl,Fin.append_right]
        simp [choicePair]
      · change Fin.append g.1 (choicePair g.2) (wordSlots k r (.inr (j,1)))=_
        rw [show wordSlots k r (.inr (j,1))=Fin.natAdd k (finProdFinEquiv (j,1)) from rfl,Fin.append_right]
        simp [choicePair]
  right_inv g:=by
    funext j
    obtain ⟨a,rfl⟩:=(wordSlots k r).surjective j
    rcases a with a|⟨a,b⟩
    · change Fin.append _ _ (wordSlots k r (.inl a))=_
      rw [show wordSlots k r (.inl a)=Fin.castAdd (r*2) a from rfl,Fin.append_left]
      rfl
    · change Fin.append _ _ (wordSlots k r (.inr (a,b)))=_
      rw [show wordSlots k r (.inr (a,b))=Fin.natAdd k (finProdFinEquiv (a,b)) from rfl,Fin.append_right]
      fin_cases b <;> simp [choicePair] <;> rfl

theorem expanded_gaussian_is_product (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Vec (k+r*2)) :
    exteriorExpandedGaussian k r A f=
      ((2:ℂ)^r*(r.factorial:ℂ))⁻¹ • (ExteriorAlgebra.ιMulti ℂ k f*quadraticSum A^r) := by
  unfold exteriorExpandedGaussian
  apply congrArg (fun x:Ext (k+r*2)=>((2:ℂ)^r*(r.factorial:ℂ))⁻¹ • x)
  rw [exterior_wedge_expand,quadratic_power_expand]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.smul_sum]
  let H : ((Fin r→Fin (k+r*2)×Fin (k+r*2))×(Fin k→Fin (k+r*2)))→Ext (k+r*2) := fun h=>
    ((∏ j,A (h.1 j).1 (h.1 j).2)*(∏ j,f j (h.2 j))) • (ExteriorAlgebra.ιMulti ℂ k (fun j=>basisV (h.2 j))*ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair h.1 j)))
  change _ = ∑ x,∑ y,H (x,y)
  rw [←Fintype.sum_prod_type H]
  let e:=choiceEquiv (k+r*2) k r
  let E:= (Equiv.prodComm (Fin r→Fin (k+r*2)×Fin (k+r*2)) (Fin k→Fin (k+r*2))).trans e
  apply Fintype.sum_equiv E.symm
  intro g
  let h:=e.symm g
  change ((∏ j,f j (g (wordSlots k r (.inl j))))*∏ j,A (g (wordSlots k r (.inr (j,0)))) (g (wordSlots k r (.inr (j,1))))) •
    ExteriorAlgebra.ιMulti ℂ (k+r*2) (fun j=>basisV (g j))=
      ((∏ j,A (h.2 j).1 (h.2 j).2)*(∏ j,f j (h.1 j))) •
        (ExteriorAlgebra.ιMulti ℂ k (fun j=>basisV (h.1 j)) *
          ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair h.2 j)))
  have hh : g=Fin.append h.1 (choicePair h.2) := (e.apply_symm_apply g).symm
  rw [←exterior_concat,mul_comm (∏ j,A (h.2 j).1 (h.2 j).2)]
  congr 1
  have he : (fun j=>basisV (g j))=Fin.append (fun j=>basisV (h.1 j)) (fun j=>basisV (choicePair h.2 j)) := by
    funext j
    rw [hh]
    refine Fin.addCases (fun a=>?_) (fun a=>?_) j <;> simp [Fin.append_left,Fin.append_right]
  rw [he]
theorem ordered_word_gaussian_product (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Vec (k+r*2)) :
    orderedWord (k+r*2) k A f =
      berezin _ (((2:ℂ)^r*(r.factorial:ℂ))⁻¹ • (ExteriorAlgebra.ιMulti ℂ k f*quadraticSum A^r)) := by
  rw [←expanded_gaussian_is_product,berezin_expansion_agrees]
#print axioms choiceEquiv
#print axioms expanded_gaussian_is_product
#print axioms ordered_word_gaussian_product
end
end XuGap.ActualU2GaussianProductRead
