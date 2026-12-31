import MassBridge.OrderedArray

/-! A countable family of compact support regions for arbitrary separated insertions, including supports which overlap in time. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
open XuGap.CommonOS
variable {f g : Fin k → Test}
open TopologicalSpace Metric
variable {ρ ε : ℝ}

abbrev CoverCode (k : ℕ) := ℕ × (Fin k → Finset ℕ)

def radius (m : ℕ) : ℝ := 1 / ((m:ℝ) + 1)

def patch (m : ℕ) (s : Finset ℕ) : Set E4 :=
  ⋃ j ∈ s, closedBall (denseSeq E4 j) (radius m)

def region (c : CoverCode k) : Region k := fun j => patch c.1 (c.2 j)

theorem region_compact (c : CoverCode k) (j : Fin k) : IsCompact (region c j) :=
  Finset.isCompact_biUnion (c.2 j) fun _ _ => isCompact_closedBall _ _

theorem compact_patch {K : Set E4} (h : IsCompact K) (m : ℕ) :
    ∃ s, K ⊆ patch m s ∧ ∀ y ∈ patch m s, ∃ x ∈ K, dist x y ≤ 2 * radius m := by
  classical
  let J := {j : ℕ // ∃ x ∈ K, dist x (denseSeq E4 j) < radius m}
  have hr : 0 < radius m := by unfold radius; positivity
  have u : K ⊆ ⋃ j : J, ball (denseSeq E4 j.val) (radius m) := by
    intro x hx
    obtain ⟨j,hj⟩ := (denseRange_denseSeq E4).exists_dist_lt x hr
    exact Set.mem_iUnion.mpr ⟨⟨j,x,hx,hj⟩,mem_ball.mpr hj⟩
  obtain ⟨s,hs⟩ := h.elim_finite_subcover _ (fun _ => isOpen_ball) u
  refine ⟨s.image Subtype.val,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,e⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion₂.mpr ⟨j.val,Finset.mem_image_of_mem _ hj,
      mem_closedBall.mpr (mem_ball.mp e).le⟩
  · intro y hy
    obtain ⟨b,hb,e⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x,hx,a⟩ := j.property
    refine ⟨x,hx,(dist_triangle x (denseSeq E4 j.val) y).trans ?_⟩
    rw [dist_comm _ y,two_mul]
    exact add_le_add a.le (mem_closedBall.mp e)

#print axioms MassBridge.CoverCode
#print axioms MassBridge.radius
#print axioms MassBridge.patch
#print axioms MassBridge.region
#print axioms MassBridge.region_compact
#print axioms MassBridge.compact_patch

end MassBridge
end
