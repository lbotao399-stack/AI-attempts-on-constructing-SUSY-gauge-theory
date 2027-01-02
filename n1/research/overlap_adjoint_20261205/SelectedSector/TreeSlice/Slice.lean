import TreeSlice.Flat

/-! Tree-slice root transport for a stored positive link, including a crossing at the periodic seam. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p q : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (Paths source center cell cell_advance crosses bond copied axial lowerCorner face)
variable {l m : ℕ} [NeZero l] [NeZero m] {R : ℕ}
    {tree : Finset (Link (l*m))} {e : Link (l*m)} (a : Paths l m tree)
    {A : Config (l*m)} {V : Config m}

def route (e : Link (l*m)) :=
  PhysicalWindows.walk e (a.route e.1) (a.back (advance e.1 e.2))

theorem route_end (e : Link (l*m)) :
    endSigned (source l m e.1) (route a e) = source l m (advance e.1 e.2) := a.end_walk e

theorem back (x : Site (l*m)) (h : ∀ f ∈ tree, A f = 1) :
    travel A x (a.back x) = 1 := by
  apply flat
  intro f hf
  have t := AxialCopies.return_reads (source l m x) (a.route x)
  rw [a.reach] at t
  rw [Paths.back,t,List.mem_reverse] at hf
  exact h _ (a.uses _ _ hf)

theorem slice (e : Link (l*m)) (h : ∀ f ∈ tree, A f = 1) :
    travel A (source l m e.1) (route a e) = A e := by
  have t : travel A (source l m e.1) (a.route e.1) = 1 :=
    flat fun f hf => h _ (a.uses _ f hf)
  rw [route,PhysicalWindows.walk,append,t,a.reach,cons,one_mul]
  simp only [letter,stepRead,stepEnd,AxialCopies.orient,if_true,back a _ h,mul_one]

theorem rooted (e : Link (l*m)) (h : ∀ f ∈ tree, A f = 1) (g : Site (l*m) → SU2) :
    travel (gauge g A) (source l m e.1) (route a e) =
      transport (g (source l m e.1)) (g (source l m (advance e.1 e.2))) (A e) := by
  rw [move g A (route_end a e),slice a e h]

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.route
#print axioms XuGap.TreeSlice.route_end
#print axioms XuGap.TreeSlice.back
#print axioms XuGap.TreeSlice.slice
#print axioms XuGap.TreeSlice.rooted
