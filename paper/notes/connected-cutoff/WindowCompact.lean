import CommonSubsequence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Finite measurements as continuous functionals on a compact window

The pointwise cutoff is applied to the sample points. A test vanishing
outside the selected region has exactly the same reading on the window.
-/
namespace Paper.Occupied
noncomputable section

theorem window_separable (E : Type*) [NormedAddCommGroup E] [ProperSpace E] (r : ℕ) :
    TopologicalSpace.SeparableSpace C(↥(Metric.closedBall (0 : E) ((r : ℝ)+1)),ℂ) :=
  inferInstance

def windowFunctional {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {X : Type*} [Fintype X] (r : ℕ) (A : E → Prop)
    (hA : ∀ u, A u → ‖u‖ ≤ (r : ℝ)+1) (y : X → E) (c : X → ℂ) :
    C(↥(Metric.closedBall (0 : E) ((r : ℝ)+1)),ℂ) →L[ℂ] ℂ := by
  classical
  exact ∑ x, if h : A (y x) then
    c x • ContinuousMap.evalCLM (M := ℂ) ℂ
      (⟨y x, by rw [Metric.mem_closedBall,dist_zero_right]; exact hA _ h⟩ :
        ↥(Metric.closedBall (0 : E) ((r : ℝ)+1)))
    else 0

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {X : Type*} [Fintype X]
    (r : ℕ) (A : E → Prop) (hA : ∀ u, A u → ‖u‖ ≤ (r : ℝ)+1)
    (y : X → E) (c : X → ℂ)

theorem windowFunctional_eval (f : E → ℂ) (hf : Continuous f) (hs : ∀ u, f u ≠ 0 → A u) :
    windowFunctional r A hA y c
      ((⟨f,hf⟩ : C(E,ℂ)).restrict (Metric.closedBall (0 : E) ((r : ℝ)+1))) =
      ∑ x, f (y x) * c x := by
  classical
  rw [windowFunctional,sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : A (y x)
  · rw [dif_pos h]
    change c x * f (y x) = f (y x) * c x
    exact mul_comm _ _
  · have hz : f (y x) = 0 := Classical.byContradiction fun hn => h (hs _ hn)
    rw [dif_neg h,hz,zero_mul]
    rfl

theorem windowFunctional_norm (S : Finset X) (hS : ∀ x, x ∈ S ↔ A (y x)) :
    ‖windowFunctional r A hA y c‖ ≤ ∑ x ∈ S, ‖c x‖ := by
  classical
  have he (p : ↥(Metric.closedBall (0 : E) ((r : ℝ)+1))) :
      ‖ContinuousMap.evalCLM (M := ℂ) ℂ p‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [one_mul]
    exact f.norm_coe_le_norm p
  rw [windowFunctional]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, if x ∈ S then ‖c x‖ else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ S
      · rw [if_pos hx,dif_pos ((hS x).mp hx),norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (he _)
      · simp only [if_neg hx,dif_neg (mt (hS x).mpr hx),norm_zero,le_refl]
    _ = _ := by rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

end
end Paper.Occupied
