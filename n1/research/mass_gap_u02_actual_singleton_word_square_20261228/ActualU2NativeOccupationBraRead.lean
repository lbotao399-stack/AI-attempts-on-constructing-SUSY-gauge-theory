import XuGap.ActualU2NativeOccupationSquare
import XuGap.ActualU2OccupationCoordinateBra
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2NativeOccupationBraRead
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2PairParticleHole
open ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis ActualU2NativeOccupiedWedge ActualU2NativeOccupationMatrix
open ActualU2OccupationCoordinateBra ActualU2LabeledMinorOrbit ActualU2IndividualOccupationRead
open ActualU2PairedTopRecursion ActualU2ExteriorBerezin ActualU2ReferenceBra ActualU2PairPfStandard
variable {n:ℕ} [NeZero n]
def pairedWedgeVectors (L:List (PVec (pairCount n)×PVec (pairCount n))):
    Fin (L.length*2)→PVec (pairCount n) :=
  fun i=>let a:Fin L.length×Fin 2:=finProdFinEquiv.symm i
          if a.2=0 then (L.get a.1).1 else (L.get a.1).2
theorem pairedWedge_as_multi (L:List (PVec (pairCount n)×PVec (pairCount n))):
    pairWedge L=ExteriorAlgebra.ιMulti ℂ (L.length*2) (pairedWedgeVectors L) := by
  unfold pairWedge
  rw [show L.map (fun p=>ExteriorAlgebra.ι ℂ p.1*ExteriorAlgebra.ι ℂ p.2)=List.ofFn ((fun p=>ExteriorAlgebra.ι ℂ p.1*ExteriorAlgebra.ι ℂ p.2) ∘ L.get) from by rw [←List.map_ofFn,List.ofFn_get],ExteriorAlgebra.ιMulti_apply,List.ofFn_mul,List.prod_flatten,List.map_ofFn]
  apply congrArg List.prod
  congr 1
  funext j
  simp [List.ofFn_succ,List.ofFn_zero,Function.comp_def]
  have h0:(finProdFinEquiv (m:=L.length) (n:=2)).symm ⟨j.val*2,by have:=j.isLt; omega⟩=(j,0) := by
    apply (finProdFinEquiv (m:=L.length) (n:=2)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]; omega
  have h1:(finProdFinEquiv (m:=L.length) (n:=2)).symm ⟨j.val*2+1,by have:=j.isLt; omega⟩=(j,1) := by
    apply (finProdFinEquiv (m:=L.length) (n:=2)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finProdFinEquiv]; omega
  have he0:pairedWedgeVectors L ⟨j.val*2,by have:=j.isLt; omega⟩=(L.get j).1:=by simp [pairedWedgeVectors,h0]
  have he1:pairedWedgeVectors L ⟨j.val*2+1,by have:=j.isLt; omega⟩=(L.get j).2:=by simp [pairedWedgeVectors,h1]
  rw [he0,he1]
  rfl
theorem native_pairWedge_matrix (L:List (Euc n×Euc n)):
    pairWedge (pairedColumns L)=ExteriorAlgebra.ιMulti ℂ (L.length*2)
      (fun j i=>nativeOccupiedMatrix L i (finProdFinEquiv.symm j)) := by
  have hh:=pairedWedge_as_multi (pairedColumns L)
  have hlen:(pairedColumns L).length=L.length:=by simp [pairedColumns]
  have he:∀ (d:ℕ) (hd:d=L.length*2) (f:Fin d→PVec (pairCount n)),
      ExteriorAlgebra.ιMulti ℂ d f=ExteriorAlgebra.ιMulti ℂ (L.length*2) (f ∘ (finCongr hd).symm) := by
    intro d hd f; subst d; simp [finCongr,Function.comp_def]
  rw [he _ (by rw [hlen])] at hh
  rw [hh]
  congr 1
  funext j i
  simp [pairedWedgeVectors,pairedColumns,nativeOccupiedMatrix,hlen,Function.comp_def,finProdFinEquiv,Fin.getElem_fin]
  have hm:(Fin.cast (by omega : L.length*2=(pairedColumns L).length*2) j).modNat= j.modNat := by
    apply Fin.ext
    rfl
  rw [hm]
  split_ifs <;> rfl
theorem native_selected_bra_minor (L:List (Euc n×Euc n)) (S:Finset (PairSlot (pairCount n)))
    (h:S.card=Fintype.card (PairIndex L.length)):
    occupationBra S ((finProdFinEquiv (m:=L.length) (n:=2)).symm.trans (canonicalFrame (I:=PairIndex L.length) S h))
      (pairWedge (pairedColumns L))=(canonicalIndividual (nativeOccupiedMatrix L) S h).det := by
  change berezin _ (ExteriorAlgebra.map _ (pairWedge (pairedColumns L)))=_
  rw [native_pairWedge_matrix,ExteriorAlgebra.map_apply_ιMulti,berezin_top]
  let e:PairIndex L.length≃Fin (L.length*2):=finProdFinEquiv
  have he:(fun i=> ((selectionRestriction S (e.symm.trans (canonicalFrame S h))) ∘
      (fun j i=>nativeOccupiedMatrix L i (e.symm j))) i)=
      Matrix.reindex e e (canonicalIndividual (nativeOccupiedMatrix L) S h)ᵀ := by
    ext i j
    rfl
  change Matrix.det ((selectionRestriction S (e.symm.trans (canonicalFrame S h))) ∘
      (fun j i=>nativeOccupiedMatrix L i (e.symm j)))=_
  calc
    _ = ((Matrix.reindex e e) (canonicalIndividual (nativeOccupiedMatrix L) S h)ᵀ).det := congrArg Matrix.det he
    _ = _ := by rw [Matrix.det_reindex_self,Matrix.det_transpose]
theorem native_bra_wrong_rank (L:List (Euc n×Euc n)) (S:Finset (PairSlot (pairCount n)))
    (e:Fin K≃↥S) (h:K≠L.length*2):
    occupationBra S e (pairWedge (pairedColumns L))=0 := by
  change berezin _ (ExteriorAlgebra.map _ (pairWedge (pairedColumns L)))=0
  rw [native_pairWedge_matrix,ExteriorAlgebra.map_apply_ιMulti,berezin_other_degree K _ h.symm]
#print axioms pairedWedge_as_multi
#print axioms native_pairWedge_matrix
#print axioms native_selected_bra_minor
#print axioms native_bra_wrong_rank
end
end XuGap.ActualU2NativeOccupationBraRead
