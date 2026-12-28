import XuGap.ActualU2OccupationCoordinateAction
import XuGap.ActualU2ReferenceBra
import XuGap.ActualU2LabeledMinorOrbit
import Mathlib.Data.List.NodupEquivFin
namespace XuGap.ActualU2OccupationCoordinateBra
noncomputable section
open scoped Matrix BigOperators
open ActualU2PairParticleHole ActualU2PairWordDeletion ActualU2ReferenceBra ActualU2ExteriorBerezin
open ActualU2LabeledMinorOrbit
variable {p K:ℕ}
def selectionRestriction (S:Finset (PairSlot p)) (e:Fin K≃↥S):PVec p→ₗ[ℂ](Fin K→ℂ) where
  toFun v j:=v (e j).val
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def occupationBra (S:Finset (PairSlot p)) (e:Fin K≃↥S):PFock p→ₗ[ℂ]ℂ:=referenceBra K (selectionRestriction S e)
theorem coordinateWord_as_wedge (L:List (PairSlot p)):
    coordinateWord L=ExteriorAlgebra.ιMulti ℂ L.length (fun i=>basisVec (L.get i)) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  unfold coordinateWord
  have hh : (List.ofFn fun i => ExteriorAlgebra.ι ℂ (basisVec (L.get i)))=(List.ofFn L.get).map (fun i=>ExteriorAlgebra.ι ℂ (basisVec i)) := by rw [List.map_ofFn]; rfl
  rw [hh,List.ofFn_get]
theorem selection_basis_outside (S:Finset (PairSlot p)) (e:Fin K≃↥S) (i:PairSlot p) (hi:i∉S):
    selectionRestriction S e (basisVec i)=0 := by
  funext j
  have hn:(e j).val≠i:=fun h=>hi (h ▸ (e j).property)
  simp [selectionRestriction,basisVec,Pi.single_apply,hn,Ne.symm hn]
theorem occupation_bra_wrong_degree (S:Finset (PairSlot p)) (e:Fin K≃↥S) (L:List (PairSlot p))
    (h:L.length≠K):occupationBra S e (coordinateWord L)=0 := by
  change berezin K (ExteriorAlgebra.map (selectionRestriction S e) (coordinateWord L))=0
  rw [coordinateWord_as_wedge,ExteriorAlgebra.map_apply_ιMulti,berezin_other_degree _ _ h]
theorem occupation_bra_wrong_set (S:Finset (PairSlot p)) (e:Fin K≃↥S) (L:List (PairSlot p))
    (hn:L.Nodup) (h:L.toFinset≠S):occupationBra S e (coordinateWord L)=0 := by
  by_cases hdeg:L.length=K
  · have hc:S.card=K:=by simpa using (Fintype.card_congr e).symm
    have hL:L.toFinset.card=K:=by simpa [List.toFinset_card_of_nodup hn] using hdeg
    have hnS:¬L.toFinset⊆S:=fun hs=>h (Finset.eq_of_subset_of_card_le hs (by omega))
    obtain ⟨i,hi,hout⟩:=Finset.not_subset.mp hnS
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp (List.mem_toFinset.mp hi)
    change berezin K (ExteriorAlgebra.map (selectionRestriction S e) (coordinateWord L))=0
    rw [coordinateWord_as_wedge,ExteriorAlgebra.map_apply_ιMulti]
    have hzero:((selectionRestriction S e) ∘ fun z=>basisVec (L.get z)) j=0 := by
      change selectionRestriction S e (basisVec (L.get j))=0
      rw [hj,selection_basis_outside _ _ _ hout]
    rw [AlternatingMap.map_coord_zero _ j hzero,map_zero]
  · exact occupation_bra_wrong_degree S e L hdeg
theorem occupation_bra_matched_unit (S:Finset (PairSlot p)) (e:Fin K≃↥S) (L:List (PairSlot p))
    (hn:L.Nodup) (h:L.toFinset=S):
    occupationBra S e (coordinateWord L)=1∨occupationBra S e (coordinateWord L)= -1 := by
  have hc:S.card=K:=by simpa using (Fintype.card_congr e).symm
  have hL:L.length=K:=by rw [←List.toFinset_card_of_nodup hn,h,hc]
  let f:Fin L.length≃↥S :=
    (List.Nodup.getEquiv L hn).trans (Equiv.subtypeEquivRight fun i=>by rw [←List.mem_toFinset,h])
  let π:Equiv.Perm (Fin K):=(finCongr hL).symm.trans (f.trans e.symm)
  have hg (j:Fin K):selectionRestriction S e (basisVec (L.get ((finCongr hL).symm j)))=Pi.single (π j) 1 := by
    funext k
    have he : (e k).val=L.get ((finCongr hL).symm j) ↔ k=π j := by
      constructor
      · intro hh
        apply e.injective
        change e k=e (e.symm (f ((finCongr hL).symm j)))
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext hh
      · intro hh
        subst k
        change (e (e.symm (f ((finCongr hL).symm j)))).val=_
        rw [Equiv.apply_symm_apply]
        rfl
    simp only [selectionRestriction,LinearMap.coe_mk,AddHom.coe_mk,basisVec,Pi.single_apply]
    rw [if_congr he rfl rfl]
  have hread:occupationBra S e (coordinateWord L)=((Equiv.Perm.sign π:ℤ):ℂ) := by
    change berezin K (ExteriorAlgebra.map (selectionRestriction S e) (coordinateWord L))=_
    rw [coordinateWord_as_wedge,ExteriorAlgebra.map_apply_ιMulti]
    have hd:∀ (d:ℕ) (hd:d=K) (g:Fin d→Fin K→ℂ),
        berezin K (ExteriorAlgebra.ιMulti ℂ d g)=berezin K
        (ExteriorAlgebra.ιMulti ℂ K (g ∘ (finCongr hd).symm)) := by
      intro d hd g; subst d; simp [finCongr,Function.comp_def]
    rw [hd _ hL]
    have hh:((selectionRestriction S e) ∘ (fun z=>basisVec (L.get z))) ∘ (finCongr hL).symm=
        fun j=>Pi.single (π j) (1:ℂ) := funext hg
    rw [hh,berezin_basis_perm]
  rw [hread]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> simp [h]
#print axioms coordinateWord_as_wedge
#print axioms selection_basis_outside
#print axioms occupation_bra_wrong_degree
#print axioms occupation_bra_wrong_set
#print axioms occupation_bra_matched_unit
end
end XuGap.ActualU2OccupationCoordinateBra
