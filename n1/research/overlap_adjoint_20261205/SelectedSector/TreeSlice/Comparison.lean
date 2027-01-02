import TreeSlice.Box

/-! The full fixed-block comparison on the original positive tree slice. The sampled field has exactly one entry per positive coarse bond. -/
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

open AxialCopies (Bonds Geometry)
variable {H : Type} {h : H} {j : Geometry H l m S T J K I}
    {Q : Config m} {r : ℝ} {B : ℕ}
    (w : Bonds j F C R s) (size : 8*l+1 + 2*F + C ≤ R)
    (hn : 2*R+1 < l*m) (one : ∀ f ∈ tree, A f = 1) (hd : 0 < d) (hu : 0 < u)
    (rule : ∀ b, obeys (j.bond h b) A d u (Q b))

def noise (V Q : Config m) (b : Link m) := chord (V b * (Q b)⁻¹)

def noiseAt (V Q : Config m) (e : Link (l*m)) :=
  if crosses l m (center l) e.1 e.2 then noise V Q (bond l m e) else 0

include a w size hn one hd hu rule in
theorem comparison (V : Config m) (ht : 0 ≤ t) (k : bounded A (source l m e.1) R t) :
    chord (A e*(copied l (center l) V e)⁻¹) ≤
      price l R F C s d u*t + noiseAt V Q e := by
  rw [noiseAt]
  split
  next i =>
    refine crossing a V hn ht k one i size (w.lengths h (bond l m e))
      (w.start h (bond l m e)) ?_
      (w.templates h (bond l m e)) hd hu (rule (bond l m e))
    rw [w.finish,source,cell_advance,if_pos i]
    rfl
  next i =>
    rw [add_zero]
    refine (internal a V hn ht k (by omega) one i).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (cost_nn (by positivity))) ht

include a w size hn one hd hu rule in
theorem local_sum (V : Config m) (e : Link (l*m)) :
    chord (A e*(copied l (center l) V e)⁻¹) ≤
      price l R F C s d u * (∑ p ∈ box (source l m e.1) R, curvature A p) + noiseAt V Q e :=
  comparison a w size hn one hd hu rule V (total_nn A (source l m e.1) R)
    (box_bound A (source l m e.1) R)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.noise
#print axioms XuGap.TreeSlice.noiseAt
#print axioms XuGap.TreeSlice.comparison
#print axioms XuGap.TreeSlice.local_sum
