import TreeSlice.Everywhere

/-! Include zero curvature by a one-sided limit of the numerical majorant. The original configuration, tag and predictor outcome are fixed throughout. -/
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

open AxialCopies (meanCost meanCost_nn)
variable {s : Finset (Bond S T I)} {b : Bond S T I} {W t : ℝ}

variable {v : SU2}

theorem all_fields (hw : 0 ≤ W) (hd : 0 < d) (hu : 0 < u) (ht : 0 ≤ t)
    (k : z.b ∈ s) (len : z.Length F C) (a : closeOn (gauge g U) z.links (W*t))
    (h : obeys z U d u v) :
    chord (transport (g z.start) (g z.finish) v) ≤ cost F C s W d u*t := by
  have j : Tendsto (fun r => cost F C s W d u * r) (𝓝[>] t) (𝓝 (cost F C s W d u*t)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  refine ge_of_tendsto j ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have b : t < r := hr
  exact any_positive hw hd hu (ht.trans_lt b) k len
    (fun e he => (a e he).trans (mul_le_mul_of_nonneg_left b.le hw)) h

theorem margin (hw : 0 ≤ W) (ht : 0 < t) (h : t ≤ band F C s W d u)
    (k : z.b ∈ s) (len : z.Length F C) (a : closeOn (gauge g U) z.links (W*t))
    {Q : Config n → SU2} (m : ∀ V, obeys z V d u (Q V)) :
    Q U = AxialCopies.predict z U ∧
      PatchGap.rightRead Q U = PatchGap.rightRead (AxialCopies.predict z) U := by
  have w := safe hw ht h k len a
  exact ⟨unique w (m U),tangent w (fun e he => (a e he).trans_lt (by linarith)) m⟩

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.all_fields
#print axioms XuGap.TreeSlice.margin
