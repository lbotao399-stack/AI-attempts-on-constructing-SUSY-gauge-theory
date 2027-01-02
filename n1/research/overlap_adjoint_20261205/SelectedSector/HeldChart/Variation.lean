import HeldChart.Motion

/-! The constants from the group chart can be chosen before the lattice and all copied edges. No derivative of the held logarithm or density occurs among the data. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

open WickJets
variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

structure Copies (K : ℕ) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) (g R : ℝ) : Prop where
  continuous : ∀ j, ContinuousAt (fun w => U w j) u
  rates : ∃ t D B : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ B ∧ t ≤ g*R ∧
    (∀ᶠ x in 𝓝 u, ∀ j, speed K x t D (fun w => fundamental (U w j))) ∧
    (∀ᶠ x in 𝓝 u, ∀ j ∈ s, speed K x t B (fun w => a w j))

omit [DecidableEq J] in
theorem left_copies (V : J → SU2) (L : J → E →L[ℝ] (Fin 3 → ℝ))
    (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D) (hb : 0 ≤ B) (scale : t ≤ g*R)
    (le : ∀ i, ‖L i‖ ≤ D)
    (q : ∀ᶠ x in 𝓝 (0:E), ∀ j ∈ s, speed K x t B (fun w => a w j)) :
    Copies K s 0 (left L V t) a g R := by
  obtain ⟨C,h,e⟩ := all_controls K
  exact ⟨fun j => (left_cont (t := t) L V j).continuousAt,
    t,rate K C D,B,ht,lt,nonnegative h hd,hb,scale,left_rate L V ht lt hd le h e,q⟩

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.Copies
#print axioms XuGap.HeldChart.left_copies
