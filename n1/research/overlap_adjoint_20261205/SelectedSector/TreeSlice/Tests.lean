import TreeSlice.Telescope

/-! Test every axial order against every ordered endpoint pair, using the same order in the two root legs of each test. -/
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

open PatchGap (Fan Predictor Bond loss minimal price closeOn)
open AxialCopies (conversion conversion_nn weak_chord)
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {f : Fan n S J} {z : Predictor n S T J K I} {F C : ℕ} {d u : ℝ}

def link (f : Fan n S J) (U : Config n) (i j : S) (k : J) :=
  travel U (f.site i) (f.route i j k)

def test (f : Fan n S J) (r : S) (U : Config n) (d : ℝ) :=
  ∀ (i j : S) (k w : J),
    chord (link f U r i w * link f U i j k * (link f U r j w)⁻¹) < d

omit [Fintype S] in
theorem triple (f : Fan n S J) (r i j : S) (k w : J) (g : Site n → SU2) (U : Config n) :
    chord (link f (gauge g U) r i w * link f (gauge g U) i j k *
      (link f (gauge g U) r j w)⁻¹) =
    chord (link f U r i w * link f U i j k * (link f U r j w)⁻¹) := by
  unfold link
  rw [move g U (f.ends r i w),move g U (f.ends i j k),move g U (f.ends r j w)]
  refine Eq.trans ?_ (AxialCopies.conjugate (g (f.site r)) _)
  congr 1
  unfold transport
  group

omit [Fintype S] in
theorem tests (r : S) (h : ∀ i j k, chord (link f (gauge g U) i j k) ≤ u)
    (s : 3*u < d) : test f r U d := by
  intro i j k w
  rw [← triple f r i j k w g]
  refine (product _ _).trans_lt ?_
  rw [AxialCopies.flip_chord]
  exact (add_le_add ((product _ _).trans (add_le_add (h r i w) (h i j k))) (h r j w)).trans_lt
    (by linarith)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.link
#print axioms XuGap.TreeSlice.test
#print axioms XuGap.TreeSlice.triple
#print axioms XuGap.TreeSlice.tests
