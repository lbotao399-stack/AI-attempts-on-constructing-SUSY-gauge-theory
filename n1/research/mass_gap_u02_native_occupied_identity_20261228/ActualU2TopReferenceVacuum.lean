import XuGap.ActualU2PairVacuumProduct
import XuGap.ActualU2TopPairFactorRead
import XuGap.ActualU2ExteriorGaussianExpansion
namespace XuGap.ActualU2TopReferenceVacuum
noncomputable section
open scoped Matrix BigOperators
open ActualU2PairParticleHole ActualU2PairVacuumProduct ActualU2ReferenceBra ActualU2TopPairFactorRead
open ActualU2PairedTopRecursion ActualU2ExteriorBerezin ActualU2ExteriorGaussianExpansion ActualU2PhysicalTopFunctional
variable {p M:ℕ} (plus:Fin p→Bool)
abbrev PlusPair (plus:Fin p→Bool):={a:Fin p//plus a=true}
def pairPlusIso : (PlusPair plus×Fin 2)≃PlusSlot plus where
  toFun z:=⟨(z.1.val,z.2),z.1.property⟩
  invFun z:=(⟨z.val.1,z.property⟩,z.val.2)
  left_inv z:=by rcases z with ⟨⟨a,h⟩,b⟩; rfl
  right_inv z:=by rcases z with ⟨⟨a,b⟩,h⟩; rfl
def pairedPlusEquiv (e:Fin M≃PlusPair plus):Fin (M*2)≃PlusSlot plus :=
  (finProdFinEquiv (m:=M) (n:=2)).symm.trans ((Equiv.prodCongr e (Equiv.refl _)).trans (pairPlusIso plus))
theorem pairedPlusEquiv_basis (e:Fin M≃PlusPair plus) (j:Fin M) (b:Fin 2):
    plusRestriction plus (pairedPlusEquiv plus e) (basisVec ((e j).val,b))=
      basisV (finProdFinEquiv (j,b)) := by
  funext i
  obtain ⟨⟨k,d⟩,rfl⟩:=(finProdFinEquiv (m:=M) (n:=2)).surjective i
  simp only [plusRestriction,LinearMap.coe_mk,AddHom.coe_mk,pairedPlusEquiv,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply,pairPlusIso]
  change basisVec ((e j).val,b) ((e k).val,d)=_
  simp only [basisVec,basisV,Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h
    have he:(e k).val=(e j).val:=congrArg Prod.fst h
    have hd:d=b:=congrArg Prod.snd h
    rw [e.injective (Subtype.ext he),hd]
  · intro h
    have hh:=(finProdFinEquiv (m:=M) (n:=2)).injective h
    have hk:k=j:=congrArg Prod.fst hh
    have hd:d=b:=congrArg Prod.snd hh
    subst k; subst d; rfl

theorem restriction_vacuumFactor_false (e:Fin M≃PlusPair plus) (a:Fin p) (ha:¬plus a=true):
    ExteriorAlgebra.map (plusRestriction plus (pairedPlusEquiv plus e)) (vacuumFactor a)=1 := by
  have hb (b:Fin 2):plusRestriction plus (pairedPlusEquiv plus e) (basisVec (a,b))=0 := by
    funext i
    change basisVec (a,b) ((pairedPlusEquiv plus e) i).val=0
    have hh:((pairedPlusEquiv plus e) i).val≠(a,b) := by
      intro he
      have hh:=((pairedPlusEquiv plus e) i).property
      rw [he] at hh
      exact ha hh
    simp [basisVec,Pi.single_apply,hh]
  unfold vacuumFactor
  rw [map_sub,map_one,map_mul,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,hb,hb,map_zero,zero_mul,sub_zero]
theorem restriction_vacuumFactor_true (e:Fin M≃PlusPair plus) (j:Fin M):
    ExteriorAlgebra.map (plusRestriction plus (pairedPlusEquiv plus e)) (vacuumFactor (e j).val)=
      1-ExteriorAlgebra.ι ℂ (basisV (finProdFinEquiv (j,0)))*
        ExteriorAlgebra.ι ℂ (basisV (finProdFinEquiv (j,1))) := by
  unfold vacuumFactor
  rw [map_sub,map_one,map_mul,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,pairedPlusEquiv_basis,pairedPlusEquiv_basis]
theorem restricted_product_filter (e:Fin M≃PlusPair plus) (L:List (Fin p)):
    ExteriorAlgebra.map (plusRestriction plus (pairedPlusEquiv plus e)) (L.map vacuumFactor).prod =
      ExteriorAlgebra.map (plusRestriction plus (pairedPlusEquiv plus e)) ((L.filter plus).map vacuumFactor).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h:plus a=true
    · simp [h,map_mul,ih]
    · simp [h,map_mul,restriction_vacuumFactor_false plus e a h,ih]

theorem top_reference_vacuum_read (e:Fin M≃PlusPair plus) (L:List (Fin p))
    (h:(L.filter plus)=List.ofFn (fun j=> (e j).val)):
    referenceBra (M*2) (plusRestriction plus (pairedPlusEquiv plus e)) (L.map vacuumFactor).prod=(-1:ℂ)^M := by
  change berezin _ (ExteriorAlgebra.map (plusRestriction plus (pairedPlusEquiv plus e)) (L.map vacuumFactor).prod)=_
  rw [restricted_product_filter plus e L,h]
  simp only [map_list_prod,List.map_ofFn,Function.comp_def,restriction_vacuumFactor_true]
  let Vlist:List ((Fin (M*2)→ℂ)×(Fin (M*2)→ℂ)) :=
    List.ofFn (fun j:Fin M=>(basisV (finProdFinEquiv (j,0)),basisV (finProdFinEquiv (j,1))))
  have hf : (List.ofFn fun x : Fin M => 1 - ExteriorAlgebra.ι ℂ (basisV (finProdFinEquiv (x,0))) * ExteriorAlgebra.ι ℂ (basisV (finProdFinEquiv (x,1)))).prod = factorProduct Vlist := by
    simp [factorProduct,Vlist,Function.comp_def]
  rw [hf]
  have hr:=top_factor_read Vlist 0 (fun i=>Fin.elim0 i) (by simp [Vlist]; omega)
  simp only [ExteriorAlgebra.ιMulti_zero_apply,one_mul] at hr
  rw [hr]
  have hlen:Vlist.length=M:=by simp [Vlist]
  rw [hlen]
  have hp : pairWedge Vlist=ExteriorAlgebra.ιMulti ℂ (M*2) (Pi.basisFun ℂ (Fin (M*2))) := by
    unfold pairWedge Vlist
    rw [List.map_ofFn,ExteriorAlgebra.ιMulti_apply,List.ofFn_mul,List.prod_flatten,List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    simp [basisV,List.ofFn_succ,List.ofFn_zero,Pi.basisFun_apply,finProdFinEquiv,mul_comm,add_comm]
  rw [hp,berezin_top]
  have hh : (fun j=>Pi.basisFun ℂ (Fin (M*2)) j)=(1:Matrix (Fin (M*2)) (Fin (M*2)) ℂ) := by
    ext i j
    simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
  have hd:Matrix.det ((Pi.basisFun ℂ (Fin (M*2))):Fin (M*2)→Fin (M*2)→ℂ)=1 := by
    change Matrix.det (fun j=>Pi.basisFun ℂ (Fin (M*2)) j)=1
    rw [hh,Matrix.det_one]
  rw [hd,mul_one]
#print axioms pairedPlusEquiv_basis
#print axioms restriction_vacuumFactor_false
#print axioms restriction_vacuumFactor_true
#print axioms restricted_product_filter
#print axioms top_reference_vacuum_read
end
end XuGap.ActualU2TopReferenceVacuum
