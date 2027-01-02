import LocalRows.ArrayData

/-! One neighborhood works for all bonds and every choice of the other row ingredients. Hence the entire affine data agree before freezing or selecting columns. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

open AxialCopies (Geometry Terms Admitted Bonds Squares center frame copied entries slopeCap
  predict orient output)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential coord gauge rows)
open ActualNativeFaceSelectorBall851 hiding Site
variable {l m : ℕ} [NeZero l] [NeZero m] {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {G : H → Link m → Site (l*m) → SU2}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r w : ℝ} {h i : H}
    {b : Link m} {p p' : Plaquette (l*m)} {α : Fin 3} {j : Fin 2}

variable (inside : Inside a live G F C w V)

include inside in
theorem local_data (i : H) (b : Link m) :
    ∀ᶠ W in 𝓝 V, ∀ d : Terms H l m,
      (data a live G F C w d W).bond i b = (entries a d W).bond i b ∧
      (data a live G F C w d W).Q i b = (entries a d W).Q i b := by
  by_cases u : retained a live i b
  · have e := open_valid (a := a.bond i b) (G i b) w (inside i b u)
    filter_upwards [((TreeSlice.copied_continuous l m).tendsto V).eventually e] with W hW
    intro d
    simp only [data,if_pos u]
    constructor
    · exact funext fun c => actual_noise _ _ _ hW.self_of_nhds _ c
    exact funext fun c => funext fun z => actual_row _ _ _ hW c z
  exact Eventually.of_forall fun W d => by simp only [data,if_neg u,and_self]

include inside in
theorem agreement [Fintype H] :
    ∀ᶠ W in 𝓝 V, ∀ d : Terms H l m, data a live G F C w d W = entries a d W := by
  have e := eventually_all.mpr fun i => eventually_all.mpr fun b => local_data inside i b
  filter_upwards [e] with W hW
  intro d
  have p := funext fun i => funext fun b => (hW i b d).1
  have u := funext fun i => funext fun b => (hW i b d).2
  have f : data a live G F C w d W =
      { entries a d W with bond := (data a live G F C w d W).bond, Q := (data a live G F C w d W).Q } :=
    rfl
  rw [f,p,u]

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.local_data
#print axioms XuGap.LocalRows.agreement
