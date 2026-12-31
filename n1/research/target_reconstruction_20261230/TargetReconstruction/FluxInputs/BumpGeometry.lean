import TargetReconstruction.FluxInputs.BumpBox

namespace TargetReconstruction.Flux.Bump
open MeasureTheory Filter Paper
open scoped Topology ContDiff
noncomputable section

variable {c : Space} {r : ℝ} {f : Space → ℝ}

/-- Membership of the cube amounts to a bound on every coordinate. -/
theorem mem_cube {n : ℕ} {y : Fin n → ℝ} :
    y ∈ cube n r ↔ ∀ i, |y i| ≤ r := by
  simp only [cube, Set.mem_Icc, Pi.le_def, abs_le, forall_and]

/-- All sufficiently small cubes lie in the region where the function is locally one. -/
theorem small_cube (h : ∀ᶠ p in 𝓝 c, f p = 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y ∈ cube 4 s, ∀ᶠ p in 𝓝 (point c y), f p = 1 := by
  have hp : Continuous (point c) := continuous_const.add
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous
  have ht : Tendsto (point c) (𝓝 0) (𝓝 c) := by
    simpa [point] using hp.continuousAt (x := 0) |>.tendsto
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (ht.eventually h.eventually_nhds)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with s hs hse
  intro y hy
  apply he
  rw [dist_zero_right]
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 < s from hs).le).mpr
    fun i => by rw [Real.norm_eq_abs]; exact mem_cube.mp hy i) hse

/-- The Euclidean distance from the center dominates every coordinate. -/
theorem abs_le_dist (c : Space) (y : Coord) (i : Fin 4) :
    |y i| ≤ dist (point c y) c := by
  rw [point, dist_eq_norm, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 y) i

/-- Each inserted endpoint gives a point of the cube at distance at least `r`. -/
theorem face (c : Space) (i : Fin 4) {z : Fin 3 → ℝ} (hz : z ∈ cube 3 r)
    {a : ℝ} (ha : |a| = r) :
    (i.insertNth a z : Coord) ∈ cube 4 r ∧ r ≤ dist (point c (i.insertNth a z)) c := by
  constructor
  · apply mem_cube.mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [Fin.insertNth_apply_same, ha]
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [Fin.insertNth_apply_succAbove]
    exact mem_cube.mp hz l
  · simpa only [Fin.insertNth_apply_same, ha] using abs_le_dist c (i.insertNth a z) i

/-- Excise the center without changing any values on or outside the faces. -/
theorem excise {k : ℕ} {x : Fin k → Space} {i : Fin k} (hr : 0 < r)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hz : ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (x j), f p = 0) :
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ j, g =ᶠ[𝓝 (x j)] 0) ∧ (∀ p, r ≤ dist p (x i) → g p = f p) ∧
      ∀ y ∉ cube 4 r, g =ᶠ[𝓝 (point (x i) y)] f := by
  let b : ContDiffBump (x i) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let g := fun p => f p * (1 - b p)
  have he (p : Space) (hp : r ≤ dist p (x i)) : g p = f p := by
    simp [g, b.zero_of_le_dist hp]
  refine ⟨g, hf.mul (contDiff_const.sub b.contDiff),
    hs.mul_right (f' := fun p => 1 - b p), ?_, he, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      filter_upwards [b.eventuallyEq_one] with p hp
      simp [g, hp]
    filter_upwards [hz j hj] with p hp
    simp [g, hp]
  intro y hy
  have hd : r < dist (point (x i) y) (x i) := by
    by_contra! h
    exact hy (mem_cube.mpr fun j => (abs_le_dist _ _ j).trans h)
  exact ((continuous_id.dist (continuous_const (y := x i))).continuousAt.eventually
    (lt_mem_nhds hd)).mono fun p hp => he p (le_of_lt hp)

end
end TargetReconstruction.Flux.Bump
