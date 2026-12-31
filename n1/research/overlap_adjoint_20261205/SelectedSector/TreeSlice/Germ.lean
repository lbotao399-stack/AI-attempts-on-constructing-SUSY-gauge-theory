import TreeSlice.Decision

/-! Hold the local gauge fixed. On a single neighborhood of the full fine configuration every permitted pair and connector decision has the generated value, uniformly over tags. -/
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

variable {v : SU2}

theorem unique (w : Safe z U g F C δ d u) (h : obeys z U d u v) :
    v = AxialCopies.predict z U := by
  have e := (z.realized _ (z.ready U g w.weak).self_of_nhds).2
  have a := (e _).mp (z.chosen_gauge U g (selected w h))
  have b := (e _).mp (z.chosen_gauge U g (AxialCopies.predicts z U))
  exact (PatchGap.transport_bij _ _).1 (ActualSU2HaarU01.mat_injective (a.trans b.symm))

theorem interior (w : Safe z U g F C δ d u)
    (a : ∀ e ∈ z.links, ‖fundamental (gauge g U e)-1‖ < δ) :
    ∀ᶠ V in 𝓝 U, Safe z V g F C δ d u := by
  have c : ∀ᶠ V in 𝓝 U, ∀ e : z.links, ‖fundamental (gauge g V e)-1‖ < δ := by
    refine eventually_all.mpr fun e => ?_
    have f : Continuous (fun V : Config n => gauge g V e) := by
      unfold PatchGap.gauge
      fun_prop
    exact (((HeldChart.continuous_input.comp f).sub continuous_const).norm.tendsto U).eventually
      (gt_mem_nhds (a _ e.property))
  filter_upwards [c] with V hV
  exact ⟨⟨w.weak.length,fun i hi => (hV ⟨i,hi⟩).le,w.weak.nn,w.weak.small,w.weak.inside⟩,
    w.pair,w.mean⟩

theorem germ (w : Safe z U g F C δ d u)
    (a : ∀ e ∈ z.links, ‖fundamental (gauge g U e)-1‖ < δ) :
    ∀ᶠ V in 𝓝 U, ∀ v, obeys z V d u v → v = AxialCopies.predict z V := by
  filter_upwards [interior w a] with V h
  exact fun _ b => unique h b

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.unique
#print axioms XuGap.TreeSlice.interior
#print axioms XuGap.TreeSlice.germ
