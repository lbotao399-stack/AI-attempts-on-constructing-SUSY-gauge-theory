import XuGap.ActualU2BerezinAnnihilation
namespace XuGap.ActualU2ExteriorGaussianExpansion
noncomputable section
open scoped Matrix BigOperators
open ActualU2ExteriorBerezin ActualU2BerezinAnnihilation ActualU2ExteriorCAR
open ActualU2OrderedSourceCongruence
open ExteriorAlgebra
def basisV {N:ℕ} (i:Fin N):Vec N:=Pi.single i 1
def letter {N:ℕ} (i:Fin N):Ext N:=ExteriorAlgebra.ι ℂ (basisV i)
theorem basisV_expand {N:ℕ} (v:Vec N) : (∑ i,v i • basisV i)=v := by
  funext j
  simp [basisV,Pi.single_apply,mul_ite]
theorem exterior_wedge_expand {N k:ℕ} (f:Fin k→Vec N):
    ExteriorAlgebra.ιMulti ℂ k f =
      ∑ g:Fin k→Fin N,(∏ j,f j (g j)) • ExteriorAlgebra.ιMulti ℂ k (fun j=>basisV (g j)) := by
  let F:MultilinearMap ℂ (fun _:Fin k=>Vec N) (Ext N):=(ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap
  change F f=_
  have hf:f=fun j=>∑ i,(f j i)•basisV i := funext (fun j=>(basisV_expand (f j)).symm)
  calc
    _ = F (fun j=>∑ i,(f j i)•basisV i) := congrArg F hf
    _ = ∑ g:Fin k→Fin N,F (fun j=>(f j (g j)) • basisV (g j)) := F.map_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      exact F.map_smul_univ _ _
def quadraticSum {N:ℕ} (A:Matrix (Fin N) (Fin N) ℂ):Ext N :=
  ∑ j:Fin N×Fin N,(A j.1 j.2) • (letter j.1*letter j.2)
def choicePair {N r:ℕ} (g:Fin r→Fin N×Fin N) (j:Fin (r*2)) : Fin N :=
  let p:Fin r×Fin 2:=finProdFinEquiv.symm j
  if p.2=0 then (g p.1).1 else (g p.1).2
theorem pair_flatten {N r:ℕ} (g:Fin r→Fin N×Fin N):
    (List.ofFn (fun j=>letter (g j).1 * letter (g j).2)).prod=
      ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair g j)) := by
  rw [ExteriorAlgebra.ιMulti_apply,List.ofFn_mul]
  rw [List.prod_flatten]
  congr 1
  simp only [List.map_ofFn]
  congr 1
  funext j
  simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
  simp only [Function.comp_apply,List.prod_cons,List.prod_nil,mul_one]
  have h0 : choicePair g ⟨j.val*2,by have:=j.isLt; omega⟩=(g j).1 := by
    rw [show (⟨j.val*2,by have:=j.isLt; omega⟩:Fin (r*2))=finProdFinEquiv (j,0) from by
      apply Fin.ext
      simp [finProdFinEquiv]; omega]
    simp [choicePair]
  have h1 : choicePair g ⟨j.val*2+1,by have:=j.isLt; omega⟩=(g j).2 := by
    rw [show (⟨j.val*2+1,by have:=j.isLt; omega⟩:Fin (r*2))=finProdFinEquiv (j,1) from by
      apply Fin.ext
      simp [finProdFinEquiv]; omega]
    simp [choicePair]
  simp [letter,h0,h1]
theorem quadratic_power_expand {N r:ℕ} (A:Matrix (Fin N) (Fin N) ℂ):
    quadraticSum A^r =
      ∑ g:Fin r→Fin N×Fin N,(∏ j,A (g j).1 (g j).2) •
        ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair g j)) := by
  let F:=MultilinearMap.mkPiAlgebraFin ℂ r (Ext N)
  have h1:F (fun _=>quadraticSum A)=quadraticSum A^r := by
    simp [F,MultilinearMap.mkPiAlgebraFin_apply,List.ofFn_const,List.prod_replicate]
  rw [←h1]
  unfold quadraticSum
  rw [F.map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [F.map_smul_univ]
  congr 1
  exact pair_flatten g
#print axioms basisV_expand
#print axioms exterior_wedge_expand
#print axioms pair_flatten
#print axioms quadratic_power_expand
end
end XuGap.ActualU2ExteriorGaussianExpansion
