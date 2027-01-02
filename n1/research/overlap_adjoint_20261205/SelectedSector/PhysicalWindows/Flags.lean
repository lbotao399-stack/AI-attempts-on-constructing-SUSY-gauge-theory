import PhysicalWindows.Windows

/-! Use both endpoints of every non-tree link. At the equality threshold the link is frozen, including across a periodic seam. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualStoredFaceSelectorPrice851 ActualNativeFaceSelectorBall851
open ActualFiniteSU2OverlapU01 (Link advance)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {seeds : Finset (Site m)} {tree : Finset (Link (l*m))} {r : ℝ}
    {e : Link (l*m)}

def close (l m : ℕ) [NeZero l] [NeZero m] (o : Index) (seeds : Finset (Site m)) (r : ℝ)
    (e : Link (l*m)) : Prop :=
  ∃ z ∈ seeds, (nativeSupDist (parent l m o (anchor e.1)) z : ℝ) ≤ 10*r ∨
    (nativeSupDist (parent l m o (anchor (advance e.1 e.2))) z : ℝ) ≤ 10*r

def frozen (l m : ℕ) [NeZero l] [NeZero m] (o : Index) (seeds : Finset (Site m))
    (tree : Finset (Link (l*m))) (r : ℝ) : Finset (Link (l*m)) := by
  classical
  exact (Finset.univ \ tree).filter (close l m o seeds r)

def liveLinks (l m : ℕ) [NeZero l] [NeZero m] (o : Index) (seeds : Finset (Site m))
    (tree : Finset (Link (l*m))) (r : ℝ) :=
  (Finset.univ \ tree) \ frozen l m o seeds tree r

theorem live_iff : e ∈ liveLinks l m o seeds tree r ↔ e ∉ tree ∧ ¬ close l m o seeds r e := by
  classical
  simp only [liveLinks,frozen,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem frame_disjoint :
    Disjoint (liveLinks l m o seeds tree r) (frozen l m o seeds tree r) :=
  Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2

theorem frame_union :
    liveLinks l m o seeds tree r ∪ frozen l m o seeds tree r = Finset.univ \ tree :=
  by
    classical
    exact Finset.sdiff_union_of_subset (Finset.filter_subset _ _)

theorem endpoints (h : e ∈ liveLinks l m o seeds tree r) {z : Site m} (hz : z ∈ seeds) :
    10*r < (nativeSupDist (parent l m o (anchor e.1)) z : ℝ) ∧
    10*r < (nativeSupDist (parent l m o (anchor (advance e.1 e.2))) z : ℝ) :=
  ⟨lt_of_not_ge (fun a => (live_iff.mp h).2 ⟨z,hz,Or.inl a⟩),
    lt_of_not_ge (fun a => (live_iff.mp h).2 ⟨z,hz,Or.inr a⟩)⟩

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.close
#print axioms XuGap.PhysicalWindows.frozen
#print axioms XuGap.PhysicalWindows.liveLinks
#print axioms XuGap.PhysicalWindows.live_iff
#print axioms XuGap.PhysicalWindows.frame_disjoint
#print axioms XuGap.PhysicalWindows.frame_union
#print axioms XuGap.PhysicalWindows.endpoints
