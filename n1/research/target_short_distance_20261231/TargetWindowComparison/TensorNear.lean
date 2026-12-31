import TargetWindowComparison.Split

/-! Control of the reflected product on the complete doubled box. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} {z : Config m} {x : Config (m+m)}

theorem head_cont : Continuous (head : Config (m+m) → Config m) :=
  continuous_pi fun _ => continuous_apply _

theorem tail_cont : Continuous (tail : Config (m+m) → Config m) :=
  continuous_pi fun _ => continuous_apply _

theorem head_mem (h : x ∈ Metric.closedBall (join z z) (1/4)) :
    head x ∈ Metric.closedBall z (1/4) := by
  rw [Metric.mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/4)] at *
  intro i
  have e := h (i.rev.castAdd m)
  rwa [join,Fin.append_left,Fin.rev_rev] at e

theorem tail_mem (h : x ∈ Metric.closedBall (join z z) (1/4)) :
    tail x ∈ Metric.closedBall z (1/4) := by
  rw [Metric.mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/4)] at *
  intro i
  have e := h (i.natAdd m)
  rwa [join,Fin.append_right] at e

theorem tensor_near {K L : Config m → ℂ} (h : Near z K) (g : Near z L) :
    Near (join z z) (tensor K L) := by
  have a : ContinuousOn (K ∘ head) (Metric.closedBall (join z z) (1/4)) :=
    h.comp head_cont.continuousOn fun _ hx => head_mem hx
  have b : ContinuousOn (L ∘ tail) (Metric.closedBall (join z z) (1/4)) :=
    g.comp tail_cont.continuousOn fun _ hx => tail_mem hx
  exact (Complex.continuous_conj.comp_continuousOn a).mul b

end
end TargetReconstruction.ShortTest
