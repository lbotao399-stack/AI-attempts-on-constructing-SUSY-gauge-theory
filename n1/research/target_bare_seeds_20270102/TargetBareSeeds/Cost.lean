import TargetBareSeeds.Tests

/-! The seminorm in OneArray.many has weight zero. A signed coordinate step costs exactly one derivative in the upper bound and has unit constant. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareDifferences (Axis Path)
open scoped ContDiff

def price (j : ℕ) (f : Test) : ℝ :=
  (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) f

theorem price_pos (j : ℕ) (f : Test) : 0 ≤ price j f := by
  unfold price
  positivity

theorem single_order (i : Fin 4) (f : Test) (j : ℕ) :
    SchwartzMap.seminorm ℂ 0 j (partialDeriv (EuclideanSpace.single i 1) f) ≤
      SchwartzMap.seminorm ℂ 0 (j+1) f := by
  let e : Space := EuclideanSpace.single i 1
  let g := SchwartzMap.fderivCLM ℂ Space ℂ f
  refine SchwartzMap.seminorm_le_bound ℂ 0 j _ (by positivity) fun x => ?_
  have h : ‖iteratedFDeriv ℝ j (fun y => g y e) x‖ ≤ ‖e‖ *
      ‖iteratedFDeriv ℝ j (g : Space → (Space →L[ℝ] ℂ)) x‖ :=
    norm_iteratedFDeriv_clm_apply_const (g.smooth _).contDiffAt le_rfl
  have he : ‖e‖ = 1 := by simp [e]
  rw [he,one_mul] at h
  change ‖x‖ ^ 0 * ‖iteratedFDeriv ℝ j (fun y => g y e) x‖ ≤ _
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖x‖ ^ 0)).trans
  change ‖x‖ ^ 0 * ‖iteratedFDeriv ℝ j (fderiv ℝ (f : Space → ℂ)) x‖ ≤ _
  rw [norm_iteratedFDeriv_fderiv]
  exact f.le_seminorm ℂ 0 (j+1) x

theorem step_order (a : Axis) (f : Test) (j : ℕ) :
    SchwartzMap.seminorm ℂ 0 j (step a f) ≤ SchwartzMap.seminorm ℂ 0 (j+1) f := by
  unfold step lower
  split <;> simpa using single_order a.1 f j

theorem word_order (s : Path) (f : Test) (j : ℕ) :
    SchwartzMap.seminorm ℂ 0 j (applyTests s f) ≤
      SchwartzMap.seminorm ℂ 0 (j+s.length) f := by
  induction s generalizing f with
  | nil => exact le_rfl
  | cons a s ih =>
    rw [applyTests,List.length_cons,← Nat.add_assoc]
    exact (ih _).trans (step_order _ _ _)

theorem derivative_cost (s : Path) (f : Test) (j D : ℕ) (h : s.length ≤ D) :
    price j (applyTests s f) ≤ price (j+D) f := by
  refine Seminorm.finset_sup_apply_le (price_pos _ _) (fun i hi => (word_order s f i).trans ?_)
  apply Seminorm.le_def.mp (Finset.le_sup (f := SchwartzMap.seminorm ℂ 0) _)
  rw [Finset.mem_range] at hi ⊢
  omega

end
end TargetBareSeeds

#print axioms TargetBareSeeds.price
#print axioms TargetBareSeeds.price_pos
#print axioms TargetBareSeeds.single_order
#print axioms TargetBareSeeds.step_order
#print axioms TargetBareSeeds.word_order
#print axioms TargetBareSeeds.derivative_cost
