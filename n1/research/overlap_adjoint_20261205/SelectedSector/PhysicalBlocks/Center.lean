import WeightedWindows.Selected

/-! Replace the spectral and zeroth-order upper bound using only equality at the center. The derivative estimates and their original weight are unchanged. -/
namespace XuGap.PhysicalBlocks
noncomputable section
open scoped BigOperators

open ColumnWeights (Precision Endpoints)
open WeightedWindows (Both Results)
open WindowJets (Bounds Geometry marked)
open WickJets (priced)
open Matrix Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {G : Type} [Fintype G] [DecidableEq G]
    {N K : ℕ} {t D B ρ μ M P T : ℝ} {τ : G → ℝ} {d : G → G → ℝ}
    {U V : E → Matrix G G ℝ} {L : Matrix G G ℝ} {j : E → G → ℝ}

theorem reuse {M₀ D₀ P₀ T₀ : ℝ} {τ₀ : G → ℝ} {j₀ : E → G → ℝ}
    {L₀ : Matrix G G ℝ}
    (h : Precision N u t D τ d ρ μ M P T U j L)
    (g : Precision 0 u t D₀ τ₀ d ρ μ M₀ P₀ T₀ V j₀ L₀)
    (e : U u = V u) :
    Precision N u t D τ d ρ μ M₀ P T U j L := by
  obtain ⟨A,b,v⟩ := g.center
  refine ⟨h.geometry,h.decay,h.floor,g.high,h.pos,h.small,h.rate,h.weight,h.constant,
    h.lower,?_,⟨A,b,?_⟩,h.price,h.matrix,h.force⟩
  · rw [e]
    exact g.upper
  rw [e]
  exact v

open ActualFiniteSU2OverlapU01
open LocalRows (tau)
variable {m : ℕ} [NeZero m]

omit [Fintype G] [DecidableEq G] in
theorem flat_rate (o : ActualNativeFaceSelectorBall851.Site m)
    (L : Link m → E →L[ℝ] (Fin 3 → ℝ)) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ e, ‖L e‖ ≤ W*tau 0 o e.1 := by
  refine ⟨∑ e, ‖L e‖,Finset.sum_nonneg (fun _ _ => norm_nonneg _),fun e => ?_⟩
  simp only [tau,pow_zero,mul_one]
  exact Finset.single_le_sum (f := fun a => ‖L a‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.reuse
#print axioms XuGap.PhysicalBlocks.flat_rate
