import TargetUniformOrder.Trajectory
import TargetUniformOrder.Forward

/-! A choice satisfying each stage has uniform bounds and the countable successive errors. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {Q : Atlas} {B : Window → Budget} {R : ℕ → Regulator}

theorem stage_window (h : ∀ n, Stage Q G j c B n (R n)) (w : Window) :
    ∀ᶠ n in atTop, boundedAt Q c (R n) B w ∧
      ∀ i ≤ n, accurate Q G j c (R n) w n i := by
  obtain ⟨u,rfl⟩ := all_windows w
  filter_upwards [eventually_ge_atTop u] with n hn
  exact (h n).2 u hn

theorem stage_bound (h : ∀ n, Stage Q G j c B n (R n))
    {k : ℕ} (l : Fin k → Paper.Field) (r : ℕ) :
    UniformBound (repeated R c l) (Q.K k r) := by
  let w : Window := ⟨k,l,r⟩
  refine ⟨1 + (B w).C,buffered (B w).order,Eventually.of_forall fun _ => ?_⟩
  filter_upwards [stage_window h w] with n hn
  exact panel_bound (Q.compact k r) (B w).order ((R n).cost_nonneg c l)
    ((R n).form c l) ((R n).cap c l) hn.1

theorem stage_reads (h : ∀ n, Stage Q G j c B n (R n)) :
    CountableReads Q G j c (rows R Regulator.size) (rows R Regulator.mesh)
      (rows R Regulator.beta) (rows R Regulator.Z) := by
  intro k l r
  refine ⟨(stage_bound h l r).probes (Q.family k r),fun i ε hε => ?_⟩
  refine Eventually.of_forall fun _ => ?_
  have hd := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  filter_upwards [stage_window h ⟨k,l,r⟩,eventually_ge_atTop i,hd] with n hn hi hδ
  exact (show ‖(R n).form c l (Q.test k r i) - target G j l (Q.test k r i)‖ <
    1 / ((n:ℝ)+1) from hn.2 i hi).trans hδ

theorem all_tests {o : Ops V} (E : Euclidean o G)
    (h : ∀ n, Stage Q G j c B n (R n)) {k : ℕ} (l : Fin k → Paper.Field)
    (f : TestSpace (Sites k)) (hf : TimeOrdered f) :
    Tendsto (fun n => (R n).form c l f) atTop (𝓝 (target G j l f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_,hm⟩ := ((stage_reads h).all E l f hf ε hε).exists
  filter_upwards [hm] with n hn
  rw [dist_eq_norm]
  exact hn

end
end TargetReconstruction.UniformOrder
