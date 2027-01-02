import TreeSlice.Compare

/-! Compare the root-to-root predictor first, then add the noise of its unique stored positive bond. Its coefficient is exactly one. -/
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

def price (l R F C : ℕ) (s : Finset (Bond S T I)) (d u : ℝ) :=
  walkCost l R + cost F C s (16*(R:ℝ)) d u

omit [NeZero l] in
theorem price_nn : 0 ≤ price l R F C s d u :=
  add_nonneg (walk_nn _ _) (cost_nn (by positivity))

include a in
theorem crossing (V : Config m) (hn : 2*R+1 < l*m) (ht : 0 ≤ t)
    (h : bounded A (source l m e.1) R t) (one : ∀ f ∈ tree, A f = 1)
    (i : crosses l m (center l) e.1 e.2)
    (size : 8*l+1 + 2*F + C ≤ R) (len : z.Length F C) (start : z.start = source l m e.1)
    (finish : z.finish = source l m (advance e.1 e.2)) (k : z.b ∈ s)
    (hd : 0 < d) (hu : 0 < u) (q : obeys z A d u v) :
    chord (A e*(copied l (center l) V e)⁻¹) ≤
      price l R F C s d u*t + chord (V (bond l m e)*v⁻¹) := by
  let G := localGauge A (source l m e.1) R
  have w := all_fields (by positivity) hd hu ht k len (common a hn ht h size len start finish) q
  rw [start,finish] at w
  rw [copied,if_pos i,AxialCopies.relative,AxialCopies.relative,price,add_mul]
  refine (triangle _ v _).trans (add_le_add ?_ (AxialCopies.reverse _ _).le)
  have cmp := AxialCopies.mismatch (G (source l m e.1)) (G (source l m (advance e.1 e.2)))
    v (A e) true
  simp only [AxialCopies.orient,if_true,AxialCopies.relative] at cmp
  exact cmp.trans (add_le_add (tree_chord a hn ht h (by omega) one) w)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.price
#print axioms XuGap.TreeSlice.price_nn
#print axioms XuGap.TreeSlice.crossing
