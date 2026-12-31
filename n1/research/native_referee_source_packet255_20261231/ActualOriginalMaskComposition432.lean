import ActualOriginalMaskMove432
noncomputable section
namespace ActualOriginalPair
variable {S E : Type*} [DecidableEq S] [Fintype S]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem maskMove_comp_disjoint (X J Y K : Finset S) (hJ : J ⊆ X) (hK : K ⊆ Y)
    (hXY : Disjoint Y X) (A B : E →L[ℂ] E) :
    (maskMove X J hJ A).comp (maskMove Y K hK B) =
      maskMove (Y∪X) (K∪J) (Finset.union_subset_union hK hJ) (A.comp B) := by
  classical
  ext v q
  change maskMove X J hJ A (maskMove Y K hK B v) q =
      maskMove (Y∪X) (K∪J) (Finset.union_subset_union hK hJ) (A.comp B) v q
  by_cases h : HasPred (Y∪X) (K∪J) (Finset.union_subset_union hK hJ) q
  · obtain ⟨m,hm,hq⟩ := h
    have hc := (addMask_allowed m X Y K hK).2 ⟨hm,hXY⟩
    have hm2 := addMask_merge m X J Y K hJ hK
    rw [←hq,←hm2,maskMove_apply_add X J hJ A _ _ hc.2,
      maskMove_apply_add Y K hK B _ _ hc.1,hm2,
      maskMove_apply_add (Y∪X) (K∪J) (Finset.union_subset_union hK hJ) _ _ _ hm]
    rfl
  · rw [maskMove_apply_none (Y∪X) (K∪J) (Finset.union_subset_union hK hJ) _ _ _ h]
    by_cases hx : HasPred X J hJ q
    · let m := Classical.choose hx
      have hm := Classical.choose_spec hx
      have hny : ¬ HasPred Y K hK m := by
        intro hy
        obtain ⟨n,hn,hnm⟩ := hy
        have hnx : Disjoint (addMask Y K hK n).val.1 X := by
          rw [hnm]
          exact hm.1
        have hu := (addMask_allowed n X Y K hK).1 ⟨hn,hnx⟩
        apply h
        refine ⟨n,hu.1,?_⟩
        rw [←addMask_merge n X J Y K hJ hK,hnm]
        exact hm.2
      rw [maskMove_apply_has X J hJ A _ _ hx]
      change A (maskMove Y K hK B v m) = 0
      rw [maskMove_apply_none Y K hK B v m hny,map_zero]
    · rw [maskMove_apply_none X J hJ A _ _ hx]
end ActualOriginalPair
end
#print axioms ActualOriginalPair.maskMove_comp_disjoint
