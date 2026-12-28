import XuGap.ActualU2PairVacuumProduct
namespace XuGap.ActualU2TopVacuumWord
noncomputable section
open CliffordAlgebra ActualU2PairParticleHole ActualU2PhysicalTopFunctional ActualU2PairVacuumProduct
open ActualU2FieldExteriorRepresentation ActualU2ActualParticleHoleWick ActualU2ReferenceBra
variable {p K:ℕ}
theorem topPairExterior_product (p:ℕ):
    topPairExterior p=(List.ofFn (fun a:Fin p=>ExteriorAlgebra.ι ℂ (basisVec (a,0))*ExteriorAlgebra.ι ℂ (basisVec (a,1)))).prod := by
  rw [topPairExterior,ExteriorAlgebra.ιMulti_apply,List.ofFn_mul,List.prod_flatten]
  congr 1
  simp only [List.map_ofFn]
  congr 1
  funext j
  simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,Function.comp_apply]
  have h0 : (finProdFinEquiv (m:=p) (n:=2)).symm ⟨j.val*2,by have:=j.isLt; omega⟩=(j,0) := by
    apply (finProdFinEquiv (m:=p) (n:=2)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]; omega
  have h1 : (finProdFinEquiv (m:=p) (n:=2)).symm ⟨j.val*2+1,by have:=j.isLt; omega⟩=(j,1) := by
    apply (finProdFinEquiv (m:=p) (n:=2)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]; omega
  simp [h0,h1]
theorem reverse_pair_product (L:List (Fin p)):
    reverse ((L.map (fun a=>ExteriorAlgebra.ι ℂ (basisVec (a,0))*ExteriorAlgebra.ι ℂ (basisVec (a,1)))).prod)=
      (L.reverse.map (fun a=>ExteriorAlgebra.ι ℂ (basisVec (a,1))*ExteriorAlgebra.ι ℂ (basisVec (a,0)))).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,reverse.map_mul,reverse_ι,ih,List.reverse_cons,List.map_append,
      List.prod_append,List.map_singleton,List.prod_singleton,List.map_nil,List.prod_nil,mul_one]
theorem field_top_product (plus:Fin p→Bool):
    fieldExterior plus (reverse (topPairExterior p))=
      (((List.ofFn (fun a:Fin p=>a)).reverse).map (pairWord plus)).prod := by
  rw [topPairExterior_product]
  have he : (List.ofFn (fun a:Fin p=>ExteriorAlgebra.ι ℂ (basisVec (a,0))*ExteriorAlgebra.ι ℂ (basisVec (a,1)))) =
      (List.ofFn (fun a:Fin p=>a)).map (fun a=>ExteriorAlgebra.ι ℂ (basisVec (a,0))*ExteriorAlgebra.ι ℂ (basisVec (a,1))) := by
    rw [List.map_ofFn]
    rfl
  rw [he,reverse_pair_product,map_list_prod]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  simp [Function.comp_def,pairWord,fieldExterior,map_mul]
theorem topFunctional_vacuum_product (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus):
    topFunctional plus e (1:PFock p)=
      referenceBra K (plusRestriction plus e) ((((List.ofFn (fun a:Fin p=>a)).reverse).map vacuumFactor).prod) := by
  change pairedReferenceBra plus e (fieldExterior plus (reverse (topPairExterior p)) 1)=_
  rw [field_top_product,actual_pair_vacuum_product]
  · rfl
  · rw [List.nodup_reverse,List.nodup_ofFn]
    exact Function.injective_id
#print axioms topPairExterior_product
#print axioms reverse_pair_product
#print axioms field_top_product
#print axioms topFunctional_vacuum_product
end
end XuGap.ActualU2TopVacuumWord
