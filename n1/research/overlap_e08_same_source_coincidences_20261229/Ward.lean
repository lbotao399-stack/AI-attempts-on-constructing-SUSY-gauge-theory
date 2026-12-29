import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

open Finset

/- With all external labels, masks, history arguments and tests fixed,
    read over the real scalars. The target need not be an algebra. -/
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem complete_row (b p Δ : Fin 6 → V) (e : Fin 6 → ℝ) (q r : ℝ)
    (L G sharp flat : V)
    (h : ∀ i, b i = p i + e i • G + Δ i)
    (he : ∑ i, e i = q - 1)
    (hp : ∑ i, p i = (r-1) • sharp - flat)
    (hΔ : q • G - L = sharp + flat - ∑ i, Δ i) :
    ∑ i, b i - (L - G) = r • sharp := by
  simp_rw [h]
  rw [sum_add_distrib, sum_add_distrib, ← sum_smul, he, hp,
    sub_smul, sub_smul, one_smul, one_smul,
    show ∑ i, Δ i = sharp + flat - (q • G - L) by rw [hΔ]; abel]
  abel

/-- Size estimation uses the completed remainder. The last term is
    multiplied by q⁻¹, with the signs of the gauge and gluino slots fixed. -/
theorem solve_remainder (q r : ℝ) (hq : q ≠ 0) (L G sharp flat S B : V)
    (hG : q • G - L = sharp + flat - S)
    (hB : B - (L - G) = r • sharp) :
    B = -flat + (r-1) • sharp + (1-q⁻¹) • (sharp + flat)
      + (1-q⁻¹) • L + q⁻¹ • S := by
  have h : q • G = sharp + flat - S + L := by rw [← hG]; abel
  have g : G = q⁻¹ • (sharp + flat - S + L) := by
    rw [← h, ← mul_smul, inv_mul_cancel₀ hq, one_smul]
  rw [show B = r • sharp + (L - G) by rw [← hB]; abel, g,
    sub_smul, sub_smul, sub_smul, one_smul, one_smul, one_smul,
    smul_add, smul_sub]
  abel

omit [Module ℝ V] in
/-- Exact telescoping between the total force, Wilson force and clover. -/
theorem forces (b₃ b₄ b₆ G W w O : V)
    (ha : W+w = b₆+G) (hb : b₄ = -w) (hc : b₃ = O-W) :
    W = b₆+G+b₄ ∧ O = b₆+G+b₄+b₃ := by
  rw [← ha, hb, hc]
  constructor <;> abel

/-- Exact shift of a physical contact allocation preserving a common
    ordered row. -/
theorem allocated (q : ℝ) (G L A : V) :
    q • (G + A) - (L + q • A) = q • G - L := by
  rw [smul_add]
  abel

#print axioms Overlap.CoincidentSource.complete_row
#print axioms Overlap.CoincidentSource.solve_remainder
#print axioms Overlap.CoincidentSource.forces
#print axioms Overlap.CoincidentSource.allocated

end Overlap.CoincidentSource
