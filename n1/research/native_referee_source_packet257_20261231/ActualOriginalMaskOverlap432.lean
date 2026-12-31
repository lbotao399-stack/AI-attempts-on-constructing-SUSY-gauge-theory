import ActualOriginalMaskMove432
import Mathlib.Tactic
noncomputable section
namespace ActualOriginalPair
variable {S E : Type*} [DecidableEq S] [Fintype S]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- True two-record chronological compatibility, with the actual same state. -/
theorem maskChain_unionPred (X J Y K : Finset S) (hJ : J ⊆ X) (hK : K ⊆ Y)
    {p q : Mask S} (hp : Disjoint p.val.1 X) (hq : addMask X J hJ p = q)
    (h : HasPred Y K hK p) :
    Disjoint Y X ∧ HasPred (Y∪X) (K∪J) (Finset.union_subset_union hK hJ) q := by
  obtain ⟨m,hm,he⟩ := h
  have hx : Disjoint (addMask Y K hK m).val.1 X := by rw [he]; exact hp
  have hh := (addMask_allowed m X Y K hK).1 ⟨hm,hx⟩
  refine ⟨hh.2,⟨m,hh.1,?_⟩⟩
  rw [←addMask_merge m X J Y K hJ hK,he,hq]

theorem maskMove_comp_overlap (X J Y K : Finset S) (hJ : J ⊆ X) (hK : K ⊆ Y)
    (A B : E→L[ℂ]E) (hd : ¬ Disjoint Y X) :
    (maskMove X J hJ A).comp (maskMove Y K hK B) = 0 := by
  classical
  ext v q
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,Pi.zero_apply]
  by_cases h : HasPred X J hJ q
  · have hh := Classical.choose_spec h
    have hn : ¬ HasPred Y K hK (Classical.choose h) := by
      intro hx
      exact hd (maskChain_unionPred X J Y K hJ hK hh.1 hh.2 hx).1
    rw [maskMove_apply_has X J hJ A _ _ h,maskMove_apply_none Y K hK B _ _ hn,map_zero]
  · exact maskMove_apply_none X J hJ A _ _ h
end ActualOriginalPair
#print axioms ActualOriginalPair.maskChain_unionPred
#print axioms ActualOriginalPair.maskMove_comp_overlap
