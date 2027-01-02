import TreeSlice.Tests

/-! Check both endpoint patches from the common weak gauge. The three legs use the prescribed routes and every signed visit. -/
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

omit [Fintype S] in
theorem small_test (r : S) {A : Finset (Link n)} (h : closeOn (gauge g U) A δ)
    (hd : 0 ≤ δ) (a : ∀ i j k, PatchGap.possible (f.list i j k) ⊆ A)
    (len : ∀ i j k, (f.route i j k).length ≤ F)
    (s : 3*(F*(conversion*δ)) < d) : test f r U d := by
  refine tests (g := g) r (fun i j k => ?_) s
  refine lower (mul_nonneg conversion_nn hd) (len i j k) fun e he => weak_chord (h _ ?_)
  apply a i j k
  rwa [PatchGap.possible,Fan.list,PatchGap.letters_reads,List.mem_toFinset]

theorem frames (w : z.WeakPatch U g F C δ)
    (s : 3*(F*(conversion*δ)) < d) :
    test z.l z.b.r U d ∧ test z.r z.b.s U d :=
  ⟨small_test _ w.test w.nn z.left_read w.length.left s,
    small_test _ w.test w.nn z.right_read w.length.right s⟩

theorem mean_control (w : z.WeakPatch U g F C δ) :
    ‖z.b.mean (z.input (gauge g U)) - 1‖ ≤
      (AxialCopies.mean_bound z.b (max F C)).choose * (price (max F C)*δ) := by
  have k := (z.size _ ((z.start,0),0) w.length w.test w.nn w.small).base
  exact ((AxialCopies.mean_bound z.b (max F C)).choose_spec.2 _ (k.trans w.inside.le)).trans
    (mul_le_mul_of_nonneg_left k (AxialCopies.mean_bound _ _).choose_spec.1)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.small_test
#print axioms XuGap.TreeSlice.frames
#print axioms XuGap.TreeSlice.mean_control
