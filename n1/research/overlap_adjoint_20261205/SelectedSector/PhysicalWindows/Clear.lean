import PhysicalWindows.Flags
import PhysicalWindows.Incidence

/-! A fixed fine stencil around an active link lies in the copied good region after the geometric delay. The statement permits arbitrary seed labels. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualStoredFaceSelectorPrice851 ActualNativeFaceSelectorBall851
open ActualFiniteSU2OverlapU01 (Link advance)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {seeds : Finset (Site m)} {tree : Finset (Link (l*m))} {r : ℝ}
    {e : Link (l*m)}

theorem clear (h : e ∈ liveLinks l m o seeds tree r) {z : Site m} (hz : z ∈ seeds)
    {f : Link (l*m)} {R b : ℕ} (hd : nativeSupDist (anchor e.1) (anchor f.1) ≤ R)
    (hb : R ≤ b*l) :
    10*r - b < (nativeSupDist (parent l m o (anchor f.1)) z : ℝ) := by
  have k := (distance_add (parent l m o (anchor e.1)) (parent l m o (anchor f.1)) z).trans
    (Nat.add_le_add_right (parent_distance o (hd.trans hb)) _)
  have a := (endpoints h hz).1.trans_le (Nat.cast_le.mpr k)
  rw [Nat.cast_add] at a
  linarith

theorem inactive {f : Link (l*m)} (hf : f ∈ tree) (c : Fin 3) :
    (f,c) ∉ activeSet (liveLinks l m o seeds tree r) :=
  fun h => (live_iff.mp (Finset.mem_product.mp h).1).1 hf

theorem tree_off {p : List ActualNativeSignedRootedPredictor851.Step}
    {x : ActualFiniteSU2OverlapU01.Site (l*m)}
    (h : ∀ f ∈ ActualNativeLocalGapRow851.pathReads x p, f ∈ tree) :
    off (activeSet (liveLinks l m o seeds tree r)) x p :=
  fun f hf => inactive (h f hf)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.clear
#print axioms XuGap.PhysicalWindows.inactive
#print axioms XuGap.PhysicalWindows.tree_off
