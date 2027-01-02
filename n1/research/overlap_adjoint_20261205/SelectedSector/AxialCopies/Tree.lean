import AxialCopies.Nearest
import PhysicalWindows.Clear

/-! The only data needed from any sampled tree are its prescribed root paths, their depth and membership. The opposite half of a walk is reconstructed from the second site's recorded path. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

open PhysicalWindows (walk activeSet liveLinks off tree_off)
variable {tree : Finset (Link (l*m))} {r : ℝ} {e : Link (l*m)}
    {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}

def source (l m : ℕ) [NeZero l] [NeZero m] (x : Site (l*m)) :=
  root l (cell l m (center l) x)

structure Paths (l m : ℕ) [NeZero l] [NeZero m] (tree : Finset (Link (l*m))) where
  route : Site (l*m) → List Step
  reach : ∀ x, endSigned (source l m x) (route x) = x
  depth : ∀ x, (route x).length ≤ 4*l
  uses : ∀ x, ∀ f ∈ pathReads (source l m x) (route x), f ∈ tree

variable (a : Paths l m tree)

def Paths.back (x : Site (l*m)) := retrace (a.route x)

theorem Paths.end_back (x : Site (l*m)) : endSigned x (a.back x) = source l m x := by
  have h := return_end (source l m x) (a.route x)
  rw [a.reach] at h
  exact h

theorem Paths.off (x : Site (l*m)) :
    PhysicalWindows.off (activeSet (liveLinks l m (center l) seeds tree r))
      (source l m x) (a.route x) := tree_off (a.uses x)

theorem Paths.return_off (x : Site (l*m)) :
    PhysicalWindows.off (activeSet (liveLinks l m (center l) seeds tree r)) x (a.back x) := by
  have h := return_reads (source l m x) (a.route x)
  rw [a.reach] at h
  apply tree_off
  intro f hf
  rw [back,h,List.mem_reverse] at hf
  exact a.uses x f hf

theorem Paths.length (e : Link (l*m)) :
    (walk e (a.route e.1) (a.back (advance e.1 e.2))).length ≤ 8*l+1 := by
  rw [walk,List.length_append,List.length_cons,back,return_length]
  have u := a.depth e.1
  have v := a.depth (advance e.1 e.2)
  omega

theorem Paths.end_walk (e : Link (l*m)) :
    endSigned (source l m e.1) (walk e (a.route e.1) (a.back (advance e.1 e.2))) =
      source l m (advance e.1 e.2) :=
  treePathEnd _ _ _ _ _ (a.reach _) (a.end_back _)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.source
#print axioms XuGap.AxialCopies.Paths
#print axioms XuGap.AxialCopies.Paths.back
#print axioms XuGap.AxialCopies.Paths.end_back
#print axioms XuGap.AxialCopies.Paths.off
#print axioms XuGap.AxialCopies.Paths.return_off
#print axioms XuGap.AxialCopies.Paths.length
#print axioms XuGap.AxialCopies.Paths.end_walk
