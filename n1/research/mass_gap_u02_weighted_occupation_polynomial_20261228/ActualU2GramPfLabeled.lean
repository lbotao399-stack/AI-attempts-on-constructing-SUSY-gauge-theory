import XuGap.ActualU2GramPfWedgeExpansion
namespace XuGap.ActualU2GramPfLabeled
noncomputable section
open scoped Matrix BigOperators
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicGramPf ActualU2QuaternionicRowDilation
open ActualU2ExteriorBerezin ActualU2ExteriorGaussianExpansion ActualU2GaussianDifferential ActualU2GaussianProductRead
open ActualU2GramPfWedgeExpansion ActualFiniteSU2OverlapU01
variable {r s:ℕ}
def pairSelected (f:Fin r→Fin s) (i:Fin (r*2)):PairIndex s :=
  let j:= (finProdFinEquiv (m:=r) (n:=2)).symm i
  (f j.1,j.2)
def selectedRows (W:QRows s r) (f:Fin r→Fin s):Matrix (Fin (r*2)) (Fin (r*2)) ℂ :=
  fun i j=> star (W (pairSelected f i) (finProdFinEquiv.symm j))
theorem pair_selected_wedge (W:QRows s r) (f:Fin r→Fin s):
    (List.ofFn (fun j=>ExteriorAlgebra.ι ℂ (columnPair W (f j) 0)*ExteriorAlgebra.ι ℂ (columnPair W (f j) 1))).prod=
      ExteriorAlgebra.ιMulti ℂ (r*2) (selectedRows W f) := by
  rw [ExteriorAlgebra.ιMulti_apply,List.ofFn_mul,List.prod_flatten,List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  simp [List.ofFn_succ,List.ofFn_zero,Function.comp_def]
  have h0 : (finProdFinEquiv (m:=r) (n:=2)).symm ⟨j.val*2,by have:=j.isLt; omega⟩=(j,0) := by
    apply (finProdFinEquiv (m:=r) (n:=2)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]; omega
  have h1 : (finProdFinEquiv (m:=r) (n:=2)).symm ⟨j.val*2+1,by have:=j.isLt; omega⟩=(j,1) := by
    apply (finProdFinEquiv (m:=r) (n:=2)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]; omega
  have he0:selectedRows W f ⟨j.val*2,by have:=j.isLt; omega⟩=columnPair W (f j) 0 := by
    funext k
    unfold selectedRows pairSelected columnPair
    simp [h0]
  have he1:selectedRows W f ⟨j.val*2+1,by have:=j.isLt; omega⟩=columnPair W (f j) 1 := by
    funext k
    unfold selectedRows pairSelected columnPair
    simp [h1]
  rw [he0,he1]
theorem pf_top_gaussianQ {m:ℕ} (A:Matrix (Fin (m*2)) (Fin (m*2)) ℂ):
    pfaffianOrdered (m*2) A=(m.factorial:ℂ)⁻¹ * berezin (m*2) (gaussianQ A^m) := by
  unfold pfaffianOrdered
  have hh (N:ℕ) (he:N=0+m*2) (A:Matrix (Fin N) (Fin N) ℂ):
      orderedWord N 0 A (fun i=>Fin.elim0 i)=berezin _ (((2:ℂ)^m*(m.factorial:ℂ))⁻¹ • (ExteriorAlgebra.ιMulti ℂ 0 (fun i=>Fin.elim0 i)*quadraticSum A^m)) := by
    subst N
    exact ordered_word_gaussian_product 0 m A _
  rw [hh _ (Nat.zero_add _).symm A]
  rw [ExteriorAlgebra.ιMulti_zero_apply,one_mul,map_smul,gaussianQ,smul_pow,map_smul,smul_eq_mul,smul_eq_mul]
  rw [div_eq_mul_inv,one_mul,inv_pow,mul_inv]
  ring
theorem weighted_gram_pf_labeled (W:QRows s r) (h:qRect W=W) (t:Fin s→ℂ):
    pairPf (gramWeighted W t*Jstd r)=
      (r.factorial:ℂ)⁻¹ * ∑ f:Fin r→Fin s,(∏ j,t (f j))*(selectedRows W f).det := by
  unfold pairPf
  rw [pf_top_gaussianQ,weighted_gram_gaussianQ W h]
  congr 1
  let F:=MultilinearMap.mkPiAlgebraFin ℂ r (Ext (r*2))
  have hf:F (fun _=>∑ a,t a • (ExteriorAlgebra.ι ℂ (columnPair W a 0)*ExteriorAlgebra.ι ℂ (columnPair W a 1)))=
      (∑ a,t a • (ExteriorAlgebra.ι ℂ (columnPair W a 0)*ExteriorAlgebra.ι ℂ (columnPair W a 1)))^r := by
    simp [F,MultilinearMap.mkPiAlgebraFin_apply,List.ofFn_const,List.prod_replicate]
  rw [←hf,F.map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [F.map_smul_univ,map_smul]
  congr 1
  change berezin (r*2) ((List.ofFn (fun j=>ExteriorAlgebra.ι ℂ (columnPair W (f j) 0)*ExteriorAlgebra.ι ℂ (columnPair W (f j) 1))).prod)=_
  rw [pair_selected_wedge,berezin_top]
#print axioms pair_selected_wedge
#print axioms pf_top_gaussianQ
#print axioms weighted_gram_pf_labeled
end
end XuGap.ActualU2GramPfLabeled
