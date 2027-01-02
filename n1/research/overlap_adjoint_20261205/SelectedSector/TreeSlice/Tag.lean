import TreeSlice.Germ

/-! A shared reference tag may select an arbitrary fallback elsewhere. It disappears on a single full-configuration neighborhood, and hence from every protected one-link derivative. -/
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

omit [NeZero n] in
theorem vary_continuous (U : Config n) (i : PhysicalWindows.Coordinate n) :
    Continuous (PatchGap.vary U i) := by
  refine continuous_pi fun e => ?_
  by_cases h : e = i.1
  · simp only [PatchGap.vary,h,if_true]
    exact (HeldChart.continuous_link.comp (continuous_single _)).mul continuous_const
  simp only [PatchGap.vary,if_neg h]
  exact continuous_const

variable {Q : Config n → SU2} (w : Safe z U g F C δ d u)
    (a : ∀ e ∈ z.links, ‖fundamental (gauge g U e)-1‖ < δ)
    (h : ∀ V, obeys z V d u (Q V))

include w a h in
theorem rule : z.branch U Q := by
  intro i
  have t := (vary_continuous U i).tendsto 0
  rw [PatchGap.vary_zero] at t
  filter_upwards [t.eventually (interior w a)] with s hs
  exact selected hs (h _)

include w a h in
theorem tangent :
    PatchGap.rightRead Q U = PatchGap.rightRead (AxialCopies.predict z) U :=
  AxialCopies.tangent z U w.weak (rule w a h)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.vary_continuous
#print axioms XuGap.TreeSlice.rule
#print axioms XuGap.TreeSlice.tangent
