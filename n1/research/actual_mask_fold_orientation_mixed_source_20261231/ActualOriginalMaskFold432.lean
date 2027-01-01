import ActualOriginalMaskComposition432
import ActualOriginalMaskOverlap432
import Mathlib.Tactic
noncomputable section
namespace ActualOriginalPair
variable {S E : Type*} [DecidableEq S] [Fintype S] [NormedAddCommGroup E] [NormedSpace ℂ E]
structure MaskRecord (S E : Type*) [DecidableEq S] [NormedAddCommGroup E] [NormedSpace ℂ E] where
  support : Finset S
  flags : Finset S
  flag_sub : flags ⊆ support
  op : E →L[ℂ] E
def merged : List (MaskRecord S E) → MaskRecord S E
  | [] => ⟨∅,∅,Finset.empty_subset _,ContinuousLinearMap.id ℂ E⟩
  | r::rs => ⟨(merged rs).support ∪ r.support,
      (merged rs).flags ∪ r.flags,
      Finset.union_subset_union (merged rs).flag_sub r.flag_sub,
      r.op.comp (merged rs).op⟩
def compatible : List (MaskRecord S E) → Prop
  | [] => True
  | r::rs => compatible rs ∧ Disjoint (merged rs).support r.support
def foldMask : List (MaskRecord S E) → State S E →L[ℂ] State S E
  | [] => ContinuousLinearMap.id ℂ (State S E)
  | r::rs => (maskMove r.support r.flags r.flag_sub r.op).comp (foldMask rs)
theorem maskMove_empty_id :
    maskMove (∅ : Finset S) ∅ (Finset.empty_subset _) (ContinuousLinearMap.id ℂ E) =
      ContinuousLinearMap.id ℂ (State S E) := by
  classical
  ext v q
  have h : addMask (∅ : Finset S) ∅ (Finset.empty_subset _) q = q := by
    apply Subtype.ext
    exact Prod.ext (by simp [addMask]) (by simp [addMask])
  nth_rewrite 1 [←h]
  rw [maskMove_apply_add _ _ _ _ _ _ (by simp)]
  rfl
theorem foldMask_compatible (rs : List (MaskRecord S E)) (h : compatible rs) :
    foldMask rs = maskMove (merged rs).support (merged rs).flags (merged rs).flag_sub (merged rs).op := by
  induction rs with
  | nil => exact maskMove_empty_id.symm
  | cons r rs ih =>
    have hh : compatible rs ∧ Disjoint (merged rs).support r.support := h
    simp only [foldMask,merged]
    rw [ih hh.1]
    exact maskMove_comp_disjoint _ _ _ _ r.flag_sub (merged rs).flag_sub hh.2 _ _
theorem foldMask_incompatible (rs : List (MaskRecord S E)) (h : ¬ compatible rs) :
    foldMask rs = 0 := by
  induction rs with
  | nil => exact (h True.intro).elim
  | cons r rs ih =>
    by_cases hc : compatible rs
    · have hd : ¬ Disjoint (merged rs).support r.support := fun hd => h ⟨hc,hd⟩
      simp only [foldMask]
      rw [foldMask_compatible _ hc]
      exact maskMove_comp_overlap _ _ _ _ r.flag_sub (merged rs).flag_sub _ _ hd
    · simp only [foldMask,ih hc]
      ext v
      simp
end ActualOriginalPair
end
#print axioms ActualOriginalPair.foldMask_compatible
#print axioms ActualOriginalPair.foldMask_incompatible
