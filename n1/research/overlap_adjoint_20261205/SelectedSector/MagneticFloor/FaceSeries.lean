import SelectedSector.FaceSquares

/-! The Wilson exponential preserves positivity on every compact
space of half-fields. Use convergence in the uniform norm. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem face_sum {ι : Type} (s : Finset ι) (v : ι → C(X × X, ℝ))
    (h : ∀ i, v i ∈ closure (faceSquares X)) :
    (∑ i ∈ s, v i) ∈ closure (faceSquares X) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact face_const le_rfl
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact face_add (h i) ih

theorem face_product {ι : Type} (s : Finset ι) (v : ι → C(X × X, ℝ))
    (h : ∀ i, v i ∈ closure (faceSquares X)) :
    (∏ i ∈ s, v i) ∈ closure (faceSquares X) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact face_const zero_le_one
  | @insert i s hi ih => rw [Finset.prod_insert hi]; exact face_mul (h i) ih

theorem face_exp {f : C(X × X, ℝ)} (hf : f ∈ closure (faceSquares X)) :
    NormedSpace.exp ℝ f ∈ closure (faceSquares X) := by
  have hp (n : ℕ) : f^n ∈ closure (faceSquares X) := by
    induction n with
    | zero => rw [pow_zero]; exact face_const zero_le_one
    | succ n ih => rw [pow_succ]; exact face_mul ih hf
  refine isClosed_closure.mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) f)
    (Eventually.of_forall fun s => ?_)
  exact face_sum s _ (fun n => face_smul (by positivity) (hp n))

theorem face_exp_apply (f : C(X × X, ℝ)) (p : X × X) :
    NormedSpace.exp ℝ f p = Real.exp (f p) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp ℝ (ContinuousMap.evalAlgHom ℝ ℝ p)
    (continuous_eval_const p) f

#print axioms XuGap.SelectedSector.face_sum
#print axioms XuGap.SelectedSector.face_product
#print axioms XuGap.SelectedSector.face_exp
#print axioms XuGap.SelectedSector.face_exp_apply
end XuGap.SelectedSector
