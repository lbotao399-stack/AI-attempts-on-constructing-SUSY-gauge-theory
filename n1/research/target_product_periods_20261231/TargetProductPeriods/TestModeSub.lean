import TargetProductPeriods.AtomModes
import TargetProductPeriods.ModeSub

/-! Pass from individual product windows to finite combinations, keeping the inner limit first. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {b u v : TestSpace (Sites k)}

theorem zero_test_modes : TestModes G j c N a β Z l 0 := by
  have h : TimeOrdered (0 : TestSpace (Sites k)) := by
    change HasCompactSupport (fun _ : Sites k => (0:ℂ)) ∧ _
    exact ⟨by simp [HasCompactSupport],support_zero _⟩
  refine ⟨h,?_⟩
  have hr : (fun m n => response c N a β Z l m n (0 : TestSpace (Sites k))) =
      fun _ _ _ => 0 := by
    funext m n ξ
    simp [response,latticeCorrelation]
  have he : answer G j l 0 = fun _ => 0 := by
    funext ξ
    simp [answer,continuum]
  rw [hr,he]
  exact zero_modes

theorem TestModes.sub {o : Ops V} (E : Euclidean o G)
    (hu : TestModes G j c N a β Z l u) (hv : TestModes G j c N a β Z l v) :
    TestModes G j c N a β Z l (u-v) := by
  refine ⟨⟨hu.1.1.sub hv.1.1,(tsupport_sub u v).trans (union_subset hu.1.2 hv.1.2)⟩,?_⟩
  have hr : (fun m n => response c N a β Z l m n (u-v : TestSpace (Sites k))) =
      fun m n ξ => response c N a β Z l m n u ξ - response c N a β Z l m n v ξ :=
    funext fun m => funext fun n => funext (response_sub m n)
  have he : answer G j l (u-v) = fun ξ => answer G j l u ξ - answer G j l v ξ :=
    funext (answer_sub E hu.1 hv.1)
  rw [hr,he]
  exact hu.2.sub hv.2

end
end TargetReconstruction.UniformOrder
