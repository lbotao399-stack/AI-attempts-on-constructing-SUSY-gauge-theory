import TreeSlice.Slice

/-! Only the fine plaquettes with bases within nine times the chosen radius enter this gauge. Each traversal is charged once. -/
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

def bounded (A : Config n) (x : Site n) (R : ℕ) (t : ℝ) :=
  ∀ y : Site n, nativeSupDist (anchor x) (anchor y) ≤ 9*R →
    ∀ i j : Fin 4, chord (face A y i j) ≤ t

def localGauge (A : Config n) (x : Site n) (R : ℕ) := axial A (lowerCorner x R)

theorem near (hn : 2*R+1 < n) (ht : 0 ≤ t) (h : bounded U x R t)
    {i : Link n} (hi : nativeSupDist (anchor x) (anchor i.1) ≤ R) :
    ‖fundamental (gauge (localGauge U x R) U i)-1‖ ≤ 16*(R:ℝ)*t :=
  AxialCopies.ball_gauge U hn ht h hi

def walkCost (l R : ℕ) := ((8*l+1:ℕ):ℝ) * (conversion * (16*(R:ℝ)))

theorem walk_nn (l R : ℕ) : 0 ≤ walkCost l R :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg conversion_nn (by positivity))

include a in
theorem tree_chord (hn : 2*R+1 < l*m) (ht : 0 ≤ t) (h : bounded A (source l m e.1) R t)
    (depth : 8*l+1 ≤ R) (one : ∀ f ∈ tree, A f = 1) :
    let G := localGauge A (source l m e.1) R
    chord (transport (G (source l m e.1)) (G (source l m (advance e.1 e.2))) (A e)) ≤
      walkCost l R*t := by
  dsimp only
  rw [← rooted a e one,walkCost,mul_assoc,mul_assoc]
  refine lower (mul_nonneg conversion_nn (by positivity)) (a.length e) fun f hf => ?_
  exact weak_chord (near hn ht h ((AxialCopies.read_radius hf).trans ((a.length e).trans depth)))

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.bounded
#print axioms XuGap.TreeSlice.localGauge
#print axioms XuGap.TreeSlice.near
#print axioms XuGap.TreeSlice.walkCost
#print axioms XuGap.TreeSlice.walk_nn
#print axioms XuGap.TreeSlice.tree_chord
