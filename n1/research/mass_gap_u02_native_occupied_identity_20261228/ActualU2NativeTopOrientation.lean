import XuGap.ActualU2TopReferenceVacuum
import XuGap.ActualU2TopVacuumWord
import XuGap.ActualU2NativeParticleHole
import Mathlib.Data.List.NodupEquivFin
namespace XuGap.ActualU2NativeTopOrientation
noncomputable section
open scoped BigOperators Matrix
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2NativeParticleHole
open ActualU2ReferenceBra ActualU2TopReferenceVacuum ActualU2TopVacuumWord ActualU2PhysicalTopFunctional ActualU2PairParticleHole

def nativePairList (n:ℕ):List (Fin (pairCount n)) := (List.ofFn fun a:Fin (pairCount n)=>a).reverse
def nativePlusList (n:ℕ):List (Fin (pairCount n)) := (nativePairList n).filter (nativePlus n)
theorem nativePlusList_nodup (n:ℕ):(nativePlusList n).Nodup := by
  apply List.Nodup.filter
  rw [nativePairList,List.nodup_reverse,List.nodup_ofFn]
  exact Function.injective_id
theorem nativePlusList_mem (n:ℕ) (a:Fin (pairCount n)): a∈nativePlusList n ↔ nativePlus n a=true := by
  simp [nativePlusList,nativePairList]
def nativePlusEquiv (n:ℕ):Fin (nativePlusList n).length≃PlusPair (nativePlus n) :=
  (List.Nodup.getEquiv (nativePlusList n) (nativePlusList_nodup n)).trans
    (Equiv.subtypeEquivRight (nativePlusList_mem n))
theorem nativePlusList_eq (n:ℕ):nativePlusList n=List.ofFn (fun j=>(nativePlusEquiv n j).val) := by
  change nativePlusList n=List.ofFn (nativePlusList n).get
  exact (List.ofFn_get _).symm

def nativePlusSiteEquiv (n:ℕ): PlusPair (nativePlus n) ≃ (Fin (Vcount n) × Fin 3) where
  toFun a := let x:Fin (Vcount n)×Fin 6 := finProdFinEquiv.symm a.val
             (x.1,⟨x.2.val,by
                have h:=a.property
                simp [nativePlus,pairWeight,localPairWeight] at h
                change a.val.val % 6 < 3
                rcases h with hh|hh
                · exact hh
                · norm_num at hh⟩)
  invFun x:=⟨finProdFinEquiv (x.1,⟨x.2.val,by omega⟩),by
    simp [nativePlus,pairWeight,localPairWeight]⟩
  left_inv a:=by
    apply Subtype.ext
    change finProdFinEquiv ((finProdFinEquiv.symm a.val).1,⟨(finProdFinEquiv.symm a.val).2.val,_⟩)=a.val
    have h:( (finProdFinEquiv.symm a.val).1, (⟨(finProdFinEquiv.symm a.val).2.val,by omega⟩:Fin 6))=finProdFinEquiv.symm a.val := rfl
    rw [h,Equiv.apply_symm_apply]
  right_inv x:=by
    rcases x with ⟨a,b⟩
    simp

theorem nativePlusList_length (n:ℕ):(nativePlusList n).length=Vcount n*3 := by
  have h:=Fintype.card_congr ((nativePlusEquiv n).trans (nativePlusSiteEquiv n))
  simpa using h
theorem native_reference_top_vacuum (g:Geometry):
    topFunctional (nativePlus g.n) (pairedPlusEquiv (nativePlus g.n) (nativePlusEquiv g.n)) (1:PFock (pairCount g.n))=1 := by
  rw [topFunctional_vacuum_product]
  change referenceBra _ _ ((nativePairList g.n).map ActualU2PairVacuumProduct.vacuumFactor).prod=1
  rw [top_reference_vacuum_read (nativePlus g.n) (nativePlusEquiv g.n) (nativePairList g.n) (nativePlusList_eq g.n),nativePlusList_length]
  have he:Even (Vcount g.n) := by
    rcases g.even with ⟨a,ha⟩
    unfold Vcount
    rw [ha]
    use a*((a+a)*((a+a)*(a+a)))
    ring
  have hh:Even (Vcount g.n*3):=he.mul_right 3
  rw [hh.neg_pow]
  simp
#print axioms nativePlusList_nodup
#print axioms nativePlusList_mem
#print axioms nativePlusList_eq
#print axioms nativePlusList_length
#print axioms native_reference_top_vacuum
end
end XuGap.ActualU2NativeTopOrientation
