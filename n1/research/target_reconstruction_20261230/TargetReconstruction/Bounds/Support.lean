import TargetReconstruction.Bounds.Nodes
import TargetReconstruction.Periodic.WordNNice

/-! # Countable families of supports and separation for large periods -/

namespace TargetReconstruction.Bounds
open Filter Paper TopologicalSpace Periodic.WordN
open scoped Topology
noncomputable section

private def balls (r : ℝ) (s : Finset ℕ) : Set Space :=
  ⋃ i ∈ s, Metric.closedBall (denseSeq Space i) r

/-- Only use balls that meet the given compact set. -/
private theorem coverCompact {K : Set Space} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset ℕ, K ⊆ balls r s ∧ ∀ x ∈ balls r s, ∃ y ∈ K, dist x y ≤ 2 * r := by
  let U := fun i => Metric.ball (denseSeq Space i) r
  let I := {i | ∃ y ∈ K, y ∈ U i}
  have hcov : K ⊆ ⋃ i ∈ I, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := (denseRange_denseSeq Space).exists_dist_lt x hr
    exact Set.mem_iUnion₂.mpr ⟨i, ⟨x, hx, hi⟩, hi⟩
  obtain ⟨t, ht, hfin, hsub⟩ := hK.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) hcov
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hsub hx)
    exact Set.mem_iUnion₂.mpr ⟨i, hfin.mem_toFinset.mpr hi, Metric.ball_subset_closedBall hxi⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨y, hy, hyi⟩ := ht (hfin.mem_toFinset.mp hi)
    refine ⟨y, hy, (dist_triangle_right x y (denseSeq Space i)).trans ?_⟩
    rw [two_mul]
    exact add_le_add (Metric.mem_closedBall.mp hxi) (Metric.mem_ball.mp hyi).le

/-- Moving both endpoints by at most twice the radius costs at most four radii. -/
private theorem margin {x y a b v : Space} {ε r : ℝ}
    (ha : dist x a ≤ 2 * r) (hb : dist y b ≤ 2 * r) (h : ε ≤ ‖a - b - v‖) :
    ε - 4 * r ≤ ‖x - y - v‖ := by
  have ht := dist_triangle4 a x (y + v) (b + v)
  rw [dist_comm a x] at ht
  simp only [dist_eq_norm, add_sub_add_right_eq_sub] at ht ha hb
  simp only [sub_add_eq_sub_sub] at ht
  linarith

private theorem countablyOnTorus (d : ℝ) : Countably (OnTorus d) := by
  intro k
  let family := fun (p : ℕ × (Fin k → Finset ℕ)) j => balls (1 / (p.1 + 1 : ℝ)) (p.2 j)
  refine ⟨Set.range family ∩ {K | OnTorus d k K},
    (Set.countable_range family).mono Set.inter_subset_left, fun _ h => h.2, ?_⟩
  rintro K ⟨hc, ε, hε, hsep⟩
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  let r := 1 / (q + 1 : ℝ)
  change r < ε / 4 at hq
  have hr : 0 < r := by unfold r; positivity
  choose s hsub hnear using fun j => coverCompact (hc j) hr
  refine ⟨family (q, s), ⟨Set.mem_range_self _, ?_⟩, hsub⟩
  change OnTorus d k (fun j => balls r (s j))
  refine ⟨fun j => (s j).isCompact_biUnion fun _ _ => isCompact_closedBall _ _,
    ε - 4 * r, by linarith, ?_⟩
  intro i j hij x hx y hy n
  obtain ⟨a, ha, hxa⟩ := hnear i x hx
  obtain ⟨b, hb, hyb⟩ := hnear j y hy
  exact margin hxa hyb (hsep i j hij a ha b hb n)

variable {k : ℕ} {K : Fin k → Set Space}

private theorem commonMargin (h : InSpace k K) :
    ∃ ε > 0, ∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, ε ≤ ‖x - y‖ := by
  have hm : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, ε ≤ ‖x - y‖ := by
    simp only [eventually_all]
    intro i j hij
    obtain ⟨r, hr, hsep⟩ := (h.2 i j hij).exists_thickenings (h.1 i) (h.1 j).isClosed
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε x hx y hy
    rw [← dist_eq_norm]
    exact hε.2.le.trans (le_of_not_gt fun hxy =>
      Set.disjoint_left.mp hsep (Metric.self_subset_thickening hr _ hx)
        (Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩))
  exact ((eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi 0).and hm).exists

/-- At period zero all shifts vanish. -/
private theorem zeroPeriod : OnTorus 0 = InSpace := by
  funext k K
  apply propext
  constructor
  · rintro ⟨hc, ε, hε, hs⟩
    refine ⟨hc, fun i j hij => Set.disjoint_left.mpr fun x hx hy => ?_⟩
    exact hε.not_ge (by simpa using hs i j hij x hx x hy 0)
  · intro h
    obtain ⟨ε, hε, hs⟩ := commonMargin h
    refine ⟨h.1, ε, hε, fun i j hij x hx y hy n => ?_⟩
    simpa only [zero_smul, sub_zero] using hs i j hij x hx y hy

private theorem normVec {d : ℝ} (hd : 0 ≤ d) {n : Index} (hn : n ≠ 0) :
    d ≤ ‖vec d n‖ := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.mp hn
  change n μ ≠ 0 at hμ
  refine le_trans ?_ (PiLp.norm_apply_le (vec d n) μ)
  rw [vec_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
  exact le_mul_of_one_le_right hd (by exact_mod_cast Int.one_le_abs hμ)

private theorem longPeriods (h : InSpace k K) : ∀ᶠ d in atTop, OnTorus d k K := by
  obtain ⟨ε, hε, hs⟩ := commonMargin h
  obtain ⟨M, hM⟩ := (isCompact_iUnion h.1).isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop (2 * M + ε), eventually_ge_atTop (0 : ℝ)] with d hd hd0
  refine ⟨h.1, ε, hε, ?_⟩
  intro i j hij x hx y hy n
  change ε ≤ ‖x - y - vec d n‖
  by_cases hn : n = 0
  · rw [hn, vec_zero, sub_zero]
    exact hs i j hij x hx y hy
  rw [norm_sub_rev]
  refine le_trans ?_ (norm_sub_norm_le (vec d n) (x - y))
  have hxM := hM x (Set.mem_iUnion.mpr ⟨i, hx⟩)
  have hyM := hM y (Set.mem_iUnion.mpr ⟨j, hy⟩)
  linarith [norm_sub_le x y, normVec hd0 hn]

theorem supportNode : SupportNode := by
  refine ⟨fun d _ => countablyOnTorus d, ?_, fun _ _ h => longPeriods h⟩
  rw [← zeroPeriod]
  exact countablyOnTorus 0

end
end TargetReconstruction.Bounds
