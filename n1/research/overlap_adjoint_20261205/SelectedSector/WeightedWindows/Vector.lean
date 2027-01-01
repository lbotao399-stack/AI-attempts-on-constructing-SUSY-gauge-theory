import WeightedWindows.Pairs

/-! A source has a factor t already at order zero. Relocate its weight before contracting the full row with the source. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets WickJets Matrix
open ColumnWeights (Endpoints Precision)
open scoped ContDiff
open Filter Topology

variable {G I : Type} {τ : G → ℝ} {Z A R L : Matrix G G ℝ}
    {K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

variable [Fintype G] {U : E → Matrix G G ℝ} {d : G → G → ℝ} {ρ σ C : ℝ}

theorem Control.vector (a : Control N u t D τ d ρ P U) (z : E → G → ℝ)
    (s : Travel N τ (toll d σ C)) (g : Geometry d) (le : σ ≤ ρ)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hq : 0 ≤ Q) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (q : ∀ i, priced N u (B*τ i) (t*Q) (fun w => z w i)) (i : G) :
    priced N u ((D+B)*τ i) (t*((C*P)*Q)) (fun w => (U w *ᵥ z w) i) := by
  obtain ⟨A,b,e⟩ := a
  have p := paid_bounds b g hc (show σ + 0 ≤ ρ by simpa using le)
  have v (j : G) : priced N u ((D+B)*τ i) (t*(pay (toll d σ C) A i j*Q))
      (fun w => U w i j * z w j) := by
    have h := KernelJets.multiply (e i j).plain (s.source hb le_rfl i j (q j))
    rw [add_mul]
    rw [show t*(pay (toll d σ C) A i j*Q) =
        A i j*(toll d σ C i j*(t*Q)) by unfold pay; ring]
    exact h
  refine WindowJets.finite _ v ht (mul_nonneg (add_nonneg hd hb) (s.nn _))
    (fun _ => mul_nonneg (p.nn _ _) hq) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (p.rows g le_rfl i) hq

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.Control.vector
