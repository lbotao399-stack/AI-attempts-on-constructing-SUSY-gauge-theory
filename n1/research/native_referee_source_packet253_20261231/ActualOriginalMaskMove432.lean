import ActualOriginalMaskCombinatorics432
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Data.Complex.Basic
noncomputable section
namespace ActualOriginalPair
variable {S E : Type*} [DecidableEq S] [Fintype S] [NormedAddCommGroup E] [NormedSpace ℂ E]
abbrev State (S : Type*) [DecidableEq S] (E : Type*) := Mask S → E
def HasPred (X J : Finset S) (hJ : J ⊆ X) (q : Mask S) : Prop :=
  ∃ m : Mask S, Disjoint m.val.1 X ∧ addMask X J hJ m = q
def maskMove (X J : Finset S) (hJ : J ⊆ X) (A : E→L[ℂ]E) :
    State S E →L[ℂ] State S E := by
  classical
  exact ContinuousLinearMap.pi (fun q =>
    if h : HasPred X J hJ q then
      A.comp (ContinuousLinearMap.proj (Classical.choose h))
    else 0)
theorem maskMove_apply_has (X J : Finset S) (hJ : J ⊆ X)
    (A : E→L[ℂ]E) (v : State S E) (q : Mask S)
    (h : HasPred X J hJ q) :
    maskMove X J hJ A v q = A (v (Classical.choose h)) := by
  classical
  simp [maskMove,h,ContinuousLinearMap.comp_apply]
theorem maskMove_apply_none (X J : Finset S) (hJ : J ⊆ X)
    (A : E→L[ℂ]E) (v : State S E) (q : Mask S)
    (h : ¬ HasPred X J hJ q) :
    maskMove X J hJ A v q = 0 := by
  classical
  simp [maskMove,h]
theorem maskMove_apply_add (X J : Finset S) (hJ : J ⊆ X)
    (A : E→L[ℂ]E) (v : State S E) (m : Mask S) (hm : Disjoint m.val.1 X) :
    maskMove X J hJ A v (addMask X J hJ m) = A (v m) := by
  classical
  have h : HasPred X J hJ (addMask X J hJ m) := ⟨m,hm,rfl⟩
  rw [maskMove_apply_has X J hJ A v _ h]
  have he := Classical.choose_spec h
  rw [addMask_inj hJ he.1 hm he.2]
theorem maskMove_sub (X J : Finset S) (hJ : J ⊆ X) (A B : E→L[ℂ]E) :
    maskMove X J hJ A - maskMove X J hJ B = maskMove X J hJ (A-B) := by
  classical
  ext v q
  by_cases h : HasPred X J hJ q
  · simp only [ContinuousLinearMap.sub_apply,Pi.sub_apply,
      maskMove_apply_has X J hJ _ _ _ h]
  · simp only [ContinuousLinearMap.sub_apply,Pi.sub_apply,
      maskMove_apply_none X J hJ _ _ _ h,sub_zero]
theorem maskMove_norm (X J : Finset S) (hJ : J ⊆ X)
    (A : E→L[ℂ]E) : ‖maskMove X J hJ A‖ ≤ ‖A‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg v))).2
  intro q
  by_cases h : HasPred X J hJ q
  · rw [maskMove_apply_has X J hJ A v q h]
    exact (A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm v _) (norm_nonneg _))
  · rw [maskMove_apply_none X J hJ A v q h,norm_zero]
    positivity
end ActualOriginalPair

end
#print axioms ActualOriginalPair.maskMove_apply_add
#print axioms ActualOriginalPair.maskMove_sub
#print axioms ActualOriginalPair.maskMove_norm
