import Paper.TwoPositive
import Paper.PositiveCutoff

/-! # A nonzero connected bilinear pair before either limit

The cutoff is fixed before taking the period, the number of block
steps, the coupling or the positions. No uniform lower bound on the
correlation, and no statement in a pure sector, is implied. -/

namespace Paper.PairFlip
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

theorem connected {δ : ℝ} (hδ : 0 < δ) :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ, IsCutoff c ∧
      (∀ g, c g ≠ 0 → ‖g.val-1‖ < δ) ∧
      ∀ (M : ℕ+) (k : ℕ) (β : ℝ) (x y : Lattice (fine (M*2*B) k)),
        0 < expectation β c (fun U =>
          latticeField x U (.bilinear true) * latticeField y U (.bilinear false)) -
          expectation β c (fun U => latticeField x U (.bilinear true)) *
          expectation β c (fun U => latticeField y U (.bilinear false)) := by
  obtain ⟨B₀,h⟩ := Wilson.index_cutoff hδ
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨c,hc,d,a⟩ := h B hB
  refine ⟨c,hc,d,fun M k β x y => ?_⟩
  have t := (a M k β).2.2
  rw [t x true,zero_mul,sub_zero]
  exact two_positive x y β hc

end
end Paper.PairFlip
