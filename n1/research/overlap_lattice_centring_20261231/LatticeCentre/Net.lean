import LatticeCentre.Jets

/-! A net consisting of actual members of the original family. Its scale
may be chosen afresh at each fixed period. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

theorem sampled {E F T : Type} [PseudoMetricSpace E] [NormedAddCommGroup F] [ProperSpace F] (K : Set E) (hK : IsCompact K) (u : T → E → F)
    (A : Set T) (h : ∀ f ∈ A, ∀ x, ‖u f x‖ ≤ 1)
    (L : ∀ f ∈ A, ∀ x y, dist (u f x) (u f y) ≤ dist x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B ⊆ A, B.Finite ∧ ∀ f ∈ A, ∃ g ∈ B, ∀ x ∈ K, dist (u f x) (u g x) ≤ ε := by
  classical
  have e : 0 < ε / 3 := by positivity
  obtain ⟨X, _, fX, cov⟩ := hK.finite_cover_balls e
  letI := fX.fintype
  let sample : T → (X → F) := fun f x => u f x
  have t : TotallyBounded (sample '' A) := by
    apply (isCompact_closedBall (0 : X → F) 1).totallyBounded.subset
    rintro _ ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => h f hf x
  obtain ⟨Y, sub, fY, cover⟩ := Metric.finite_approx_of_totallyBounded t _ e
  choose rep hr he using fun y : Y => sub y.property
  letI := fY.fintype
  refine ⟨Set.range rep, Set.range_subset_iff.mpr hr, Set.finite_range rep, ?_⟩
  intro f hf
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (cover (mem_image_of_mem sample hf))
  obtain ⟨hyY, near⟩ := Set.mem_iUnion.mp hy
  let z : Y := ⟨y, hyY⟩
  have hz : dist (sample f) (sample (rep z)) < ε / 3 := by
    rw [he z]; exact near
  refine ⟨rep z, mem_range_self z, fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (cov hx)
  obtain ⟨hwX, xw⟩ := Set.mem_iUnion.mp hw
  have b : dist (u f w) (u (rep z) w) < ε / 3 := (dist_pi_lt_iff e).mp hz ⟨w, hwX⟩
  have a := (L f hf x w).trans_lt (Metric.mem_ball.mp xw)
  have c := (L (rep z) (hr z) x w).trans_lt (Metric.mem_ball.mp xw)
  rw [dist_comm] at c
  exact (dist_triangle4 (u f x) (u f w) (u (rep z) w) (u (rep z) x)).trans (by linarith)

end LatticeCentre

#print axioms LatticeCentre.sampled
