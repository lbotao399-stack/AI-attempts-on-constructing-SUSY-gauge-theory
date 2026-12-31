import TreeSlice.Held

/-! Fix a signed visit only after proving agreement of the positive bond germs. The derivative is taken on the stored positive link, including in a reversed traversal. -/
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

open PatchGap (vary rightRead slope)
open AxialCopies (predict orient)

omit [NeZero n] in
theorem right_eq {Q P : Config n → SU2} (h : Q =ᶠ[𝓝 U] P) :
    rightRead Q U = rightRead P U := by
  funext c i
  have t := (vary_continuous U i).tendsto 0
  rw [PatchGap.vary_zero] at t
  have r : (fun x => fundamental (Q (vary U i x))) =ᶠ[𝓝 0]
      (fun x => fundamental (P (vary U i x))) := by
    filter_upwards [t.eventually h] with x e
    exact congrArg fundamental e
  have a : PatchGap.slope Q U i = PatchGap.slope P U i := r.deriv_eq
  rw [rightRead,rightRead,a,h.self_of_nhds]

theorem all_tags (hw : 0 ≤ W) (ht : 0 < t) (h : t ≤ band F C s W d u)
    (k : z.b ∈ s) (len : z.Length F C) (a : closeOn (gauge g U) z.links (W*t)) :
    ∀ᶠ A in 𝓝 U, ∀ (Q : Config n → SU2), (∀ V, obeys z V d u (Q V)) →
      ∀ i : Bool, orient i (Q A) = orient i (predict z A) ∧
        rightRead (fun V => orient i (Q V)) A =
          rightRead (fun V => orient i (predict z V)) A := by
  have w := safe hw ht h k len a
  have y := germ w (fun e he => (a e he).trans_lt (by linarith))
  filter_upwards [y.eventually_nhds] with A hA
  intro Q rule i
  refine ⟨congrArg (orient i) (hA.self_of_nhds _ (rule A)),right_eq ?_⟩
  filter_upwards [hA] with V hV
  exact congrArg (orient i) (hV _ (rule V))

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.right_eq
#print axioms XuGap.TreeSlice.all_tags
