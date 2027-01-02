import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Set.Finite.Range

/-! # Finite uniform tests on a compact set

First sample the arguments on a finite net. Then cover the restricted
family of value vectors by balls centered in that family, and pull the
centers back to actual indices. Both empty sets are allowed.
-/
namespace Paper.Occupied

/-- The argument only needs a distinguished zero in the test space. -/
theorem compact_test_net {ι E : Type*} [PseudoMetricSpace E] [Zero E]
    {K : Set E} (hK : IsCompact K) (A : Set ι) (L : ι → E → ℂ)
    (hl : ∀ i ∈ A, ∀ x y : E, dist (L i x) (L i y) ≤ dist x y)
    (hz : ∀ i ∈ A, L i 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, (∀ i ∈ s, i ∈ A) ∧
      ∀ i ∈ A, ∃ j ∈ s, ∀ x ∈ K, dist (L i x) (L j x) ≤ ε := by
  obtain ⟨t,_,ht,hcover⟩ := hK.finite_cover_balls (half_pos (half_pos hε))
  letI : Fintype t := ht.fintype
  let F (i : ι) (p : t) := L i p.val
  have hc : IsCompact (Set.pi Set.univ fun p : t =>
      Metric.closedBall (0 : ℂ) (dist p.val 0)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hb : TotallyBounded (F '' A) := by
    refine hc.totallyBounded.subset ?_
    rintro _ ⟨i,hi,rfl⟩ p _
    exact Metric.mem_closedBall.mpr (by simpa only [hz i hi] using hl i hi p.val 0)
  obtain ⟨v,hv,hf,hballs⟩ := Metric.finite_approx_of_totallyBounded hb _ (half_pos hε)
  obtain ⟨s,hs,hfin,heq⟩ := hf.exists_subset_finite_image_eq hv
  refine ⟨hfin.toFinset,fun i hi => hs (hfin.mem_toFinset.mp hi),?_⟩
  intro i hi
  obtain ⟨z,hzv,hiz⟩ := Set.mem_iUnion₂.mp (hballs (Set.mem_image_of_mem F hi))
  rw [← heq] at hzv
  obtain ⟨j,hj,rfl⟩ := hzv
  refine ⟨j,hfin.mem_toFinset.mpr hj,fun x hx => ?_⟩
  obtain ⟨p,hp,hxp⟩ := Set.mem_iUnion₂.mp (hcover hx)
  have hd : dist x p ≤ ε/2/2 := (Metric.mem_ball.mp hxp).le
  have hvp : dist (L i p) (L j p) ≤ ε/2 :=
    (dist_le_pi_dist (F i) (F j) ⟨p,hp⟩).trans (Metric.mem_ball.mp hiz).le
  refine (dist_triangle4_right _ _ (L i p) (L j p)).trans ?_
  exact (add_le_add ((add_le_add ((hl i hi x p).trans hd)
    ((hl j (hs hj) x p).trans hd)).trans_eq (add_halves _)) hvp).trans_eq (add_halves _)

end Paper.Occupied
