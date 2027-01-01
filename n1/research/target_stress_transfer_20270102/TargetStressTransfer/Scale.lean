import TargetStressTransfer.Orders

/-! The high-energy test estimate follows directly from the time derivatives of the scaled test. There are no frequency partitions. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
theorem price {E L : ℝ} (p : 0 < E) (q : 0 < L) (j n : ℕ) {B : ℝ → ℝ}
    {A C : ℝ} (a : 0 ≤ A)
    (s : (level E j-E/2)^n * A ≤ C*(L/E)^4 / (L/E)^n * B (level E (j+1))) :
    A ≤ tail B (2^n*C) E L n j := by
  have u : 0 < level E j / 2 := by unfold level; positivity
  have v : level E j / 2 ≤ level E j-E/2 := by linarith [level_upper j p]
  have b := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u.le v n) a).trans s
  rw [mul_comm,← le_div_iff₀ (pow_pos u n)] at b
  apply b.trans_eq
  unfold tail level
  simp only [div_pow,mul_pow]
  field_simp

theorem by_derivatives (sp : U.SpectrumIn forwardCone)
    {E L a b : ℝ} (p : 0 < E) (q : 0 < L) {K : ℝ → Op} {B : ℝ → ℝ}
    (h : Compress (band U) K) (s : ‖K E‖ ≤ a * (L/E)^4 * B E)
    {n : ℕ}
    (z : ∀ F, E ≤ F → ‖rise (momentum U F 0) n (K F)‖ ≤ b*(L/E)^4 / (L/E)^n * B F) :
    TargetStressDecay.Test (band U) K B a (2^n*b) E L n := by
  have axis (j : ℕ) :
      (level E j-E/2)^n * ‖band U (E/2) * K (level E (j+1)) * (1 - band U (level E j))‖ ≤
        b*(L/E)^4 / (L/E)^n * B (level E (j+1)) ∧
      (level E j-E/2)^n * ‖(1 - band U (level E j)) * K (level E (j+1)) * band U (E/2)‖ ≤
        b*(L/E)^4 / (L/E)^n * B (level E (j+1)) := by
    have d := level_upper (j+1) p
    have r := p.trans_le d
    have f := both (h _ _ r le_rfl) ((windows U).left _ _ r le_rfl)
    have step := separated U sp (u := E/2) (by positivity) (by linarith [level_upper j p])
      (level_step j p) n f.1 f.2
    exact ⟨step.1.trans (z _ d),step.2.trans (z _ d)⟩
  exact ⟨h,s,fun j => price p q j n (norm_nonneg _) (axis j).1,
    fun j => price p q j n (norm_nonneg _) (axis j).2⟩

end
end TargetStressTransfer

#print axioms TargetStressTransfer.price
#print axioms TargetStressTransfer.by_derivatives
