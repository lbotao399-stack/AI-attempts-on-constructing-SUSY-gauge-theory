import TargetUniformOrder.Controls

/-! Successive errors characterize the outer limit once the inner limits exist. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {K : Set X} {e : ℕ → TestSpace X} {A : ArrayForm X}

variable {f : TestSpace X} {z : ℂ} {S : ℕ → ℂ}

theorem Close.of_limits
    (hi : ∀ᶠ m in atTop, Tendsto (fun n => A m n f) atTop (𝓝 (S m)))
    (ho : Tendsto S atTop (𝓝 z)) : Close A f z := by
  intro ε hε
  filter_upwards [hi,Metric.tendsto_nhds.mp ho _ (half_pos hε)] with m hm he
  filter_upwards [Metric.tendsto_nhds.mp hm _ (half_pos hε)] with n hn
  rw [← dist_eq_norm]
  exact (dist_triangle _ (S m) _).trans_lt (by linarith)

theorem Close.outer (h : Close A f z)
    (hi : ∀ᶠ m in atTop, Tendsto (fun n => A m n f) atTop (𝓝 (S m))) :
    Tendsto S atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h _ (half_pos hε),hi] with m hm hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact le_of_tendsto ((hn.sub_const z).norm) (hm.mono fun _ h' => h'.le)

theorem Close.refine {φ : ℕ → ℕ → ℕ} (h : Close A f z)
    (hφ : ∀ m, StrictMono (φ m)) : Close (fun m n => A m (φ m n)) f z :=
  fun ε hε => (h ε hε).mono fun m hm => (hφ m).tendsto_atTop.eventually hm

theorem UniformBound.probes (h : UniformBound A K) (he : OnFamily K e) :
    ProbeBounds A e := by
  obtain ⟨B,t,h⟩ := h
  have hb : ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ i, ‖A m n (e i)‖ ≤ max B 0 * gauge t (e i) :=
    h.mono fun _ hm => hm.mono fun _ hn i => (hn _ (he.1 i)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _))
  exact ⟨⟨t,hb.mono fun _ hm => ⟨max B 0,le_max_right _ _,hm⟩⟩,
    t,max B 0,le_max_right _ _,hb.mono fun _ hm i => hm.mono fun _ hn => hn i⟩

end
end TargetReconstruction.UniformOrder
