import TargetReconstruction.Cutoff.Nodes
import TargetReconstruction.ScalingClause.Family

/-!
# Approximation by grid translations

The nearest grid translations converge in Schwartz space and eventually preserve
separation within fixed compact sets.
-/

namespace TargetReconstruction
open Filter Paper
open scoped Topology SchwartzMap Pointwise
noncomputable section

namespace CutoffProof

lemma exists_grid_tendsto (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (ha₀ : Tendsto a atTop (𝓝 0)) (b : Space) :
    ∃ m : ℕ → Fin 4 → ℤ,
      Tendsto (fun n => a n • (WithLp.toLp 2 fun μ => (m n μ : ℝ) : Space)) atTop (𝓝 b) := by
  let m := fun (n : ℕ) (μ : Fin 4) => round (b μ / a n)
  have h : Tendsto (fun n μ => a n * (m n μ : ℝ)) atTop (𝓝 (fun μ => b μ)) := by
    refine tendsto_pi_nhds.mpr fun μ => tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ha₀
    rw [Real.dist_eq, abs_sub_comm]
    calc
      _ = |a n * (b μ / a n - (m n μ : ℝ))| := by
        rw [mul_sub, mul_div_cancel₀ _ (ha n).ne']
      _ ≤ a n := by
        rw [abs_mul, abs_of_pos (ha n)]
        exact mul_le_of_le_one_right (ha n).le ((abs_sub_round _).trans (by norm_num))
  exact ⟨m, ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).tendsto _).comp h⟩

lemma near_separation {ε : ℝ} {x y b u v z : Space}
    (hu : u ∈ Metric.closedBall b (ε / 3)) (hv : v ∈ Metric.closedBall b (ε / 3))
    (h : ε ≤ ‖x - y - z‖) : ε / 3 ≤ ‖x + u - (y + v) - z‖ := by
  have huv := (dist_triangle_right u v b).trans
    (add_le_add (Metric.mem_closedBall.mp hu) (Metric.mem_closedBall.mp hv))
  rw [dist_eq_norm] at huv
  have ht := norm_sub_le (x + u - (y + v) - z) (u - v)
  rw [show x + u - (y + v) - z - (u - v) = x - y - z by abel] at ht
  linarith

end CutoffProof

open CutoffProof

theorem nearNode : NearNode := by
  intro V d a ha ha₀ b k v f f' hsep hf'
  obtain ⟨ε, hε, hcompact, hpair⟩ := hsep
  obtain ⟨m, hm⟩ := exists_grid_tendsto a ha ha₀ b
  let t := fun n => a n • (WithLp.toLp 2 fun μ => (m n μ : ℝ) : Space)
  let K := fun j => tsupport (f j) + Metric.closedBall b (ε / 3)
  have hK (j) : IsCompact (K j) := by
    have hj : IsCompact (tsupport (f j)) := hcompact _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    exact hj.add (isCompact_closedBall _ _)
  have hs (c : Space) (hc : c ∈ Metric.closedBall b (ε / 3)) (j) :
      tsupport (Scaling.tr c (f j)) ⊆ K j := by
    refine closure_minimal (fun x hx => ?_) (hK j).isClosed
    exact ⟨x - c, subset_closure hx, c, hc, sub_add_cancel x c⟩
  have hb (j) : f' j = Scaling.tr b (f j) := by
    ext x
    simpa using hf' j (x - b)
  have hr : 0 < ε / 3 := by positivity
  refine ⟨m, fun n j => Scaling.tr (t n) (f j), K, fun j => (hK j).isClosed,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n j x
    simp [t]
  · exact (hm.eventually (Metric.closedBall_mem_nhds b hr)).mono fun n hn => hs (t n) hn
  · intro j
    rw [hb]
    exact hs b (Metric.mem_closedBall_self hr.le) j
  · intro j
    rw [hb]
    exact ((Scaling.continuous_translate (f j)).tendsto b).comp hm
  · intro h hh
    refine ⟨ε / 3, hr, ?_, List.pairwise_ofFn.mpr ?_⟩
    · intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      exact (hK j).of_isClosed_subset (isClosed_tsupport _) (hh j)
    · intro i j hij x hx y hy n
      obtain ⟨x₀, hx₀, u, hu, rfl⟩ := hh i hx
      obtain ⟨y₀, hy₀, w, hw, rfl⟩ := hh j hy
      exact near_separation hu hw (List.pairwise_ofFn.mp hpair hij x₀ hx₀ y₀ hy₀ n)

end
end TargetReconstruction
