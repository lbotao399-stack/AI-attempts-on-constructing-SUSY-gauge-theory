import TargetThinQuotient.Recover

/-! The one-insertion comparison in step four passes to any profile in the selected cell. The bound also applies to a single chosen vector without a linear choice of comparison coefficients. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I B E : Type} [Fintype I] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {v : I → B} {K δ κ : ℝ}
theorem profile (c : cost v K) (T : B →L[ℂ] E) (k : 0 ≤ K)
    (p : 0 ≤ κ) (d : 0 ≤ δ) (s : K * δ ≤ 1/2)
    (h : ∀ i, ∃ e, ‖e‖ ≤ δ ∧ ‖T (v i + e)‖ ≤ κ)
    {P D : ℝ} {z : E}
    (b : ∃ y, ‖y‖ ≤ P * D ∧ ‖z - T y‖ ≤ κ * D) :
    ‖z‖ ≤ (1 + 2 * K * P) * κ * D := by
  obtain ⟨y,g,e⟩ := b
  have r := recover c T k p d s h
  calc
    ‖z‖ ≤ ‖z - T y‖ + ‖T y‖ := norm_le_norm_sub_add _ _
    _ ≤ κ * D + (2 * K * κ) * (P * D) := add_le_add e ((T.le_opNorm _).trans
      (mul_le_mul r g (norm_nonneg _) (by positivity)))
    _ = _ := by ring

end
end TargetThinQuotient

#print axioms TargetThinQuotient.profile
