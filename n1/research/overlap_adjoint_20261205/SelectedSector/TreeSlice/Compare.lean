import TreeSlice.Ball

/-! A crossing uses the same axial gauge on the entire tree walk and on both endpoint patches. An internal link closes at one root. -/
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

open AxialCopies (weak_chord conversion conversion_nn)
variable {t : ℝ}

open PatchGap (Fan Predictor Bond closeOn)
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {z : Predictor (l*m) S T J K I} {F C : ℕ} {d u : ℝ}
    {s : Finset (Bond S T I)} {v : SU2}

include a in
theorem internal (V : Config m) (hn : 2*R+1 < l*m) (ht : 0 ≤ t)
    (h : bounded A (source l m e.1) R t) (depth : 8*l+1 ≤ R) (one : ∀ f ∈ tree, A f = 1)
    (i : ¬crosses l m (center l) e.1 e.2) :
    chord (A e*(copied l (center l) V e)⁻¹) ≤ walkCost l R*t := by
  have k := tree_chord a hn ht h depth one
  have w : source l m (advance e.1 e.2) = source l m e.1 := by
    rw [source,cell_advance,if_neg i,source]
  dsimp only at k
  rw [copied,if_neg i,inv_one,mul_one]
  simpa only [w,transport,AxialCopies.conjugate] using k

include a in
theorem common (hn : 2*R+1 < l*m) (ht : 0 ≤ t) (h : bounded A (source l m e.1) R t)
    (size : 8*l+1 + 2*F + C ≤ R) (len : z.Length F C) (start : z.start = source l m e.1)
    (finish : z.finish = source l m (advance e.1 e.2)) :
    closeOn (gauge (localGauge A (source l m e.1) R) A) z.links (16*(R:ℝ)*t) := by
  intro f hf
  have b : endSigned z.start (route a e) = z.finish := by rw [start,finish,route_end]
  apply near hn ht h
  rw [← start]
  exact (AxialCopies.crossing_radius len b (a.length e)
    (z.sub_crossing _ hf)).trans size

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.internal
#print axioms XuGap.TreeSlice.common
