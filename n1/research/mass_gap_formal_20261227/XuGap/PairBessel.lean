import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two orthogonal rows of equal norm

Use only the Hilbert space inequality, including zero rows.
-/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {K X : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype X]

theorem paired_bessel {a b : K} (h : ⟪a,b⟫_ℂ = 0) (k : ‖b‖ = ‖a‖) (z : K) :
    ‖⟪a,z⟫_ℂ‖^2 + ‖⟪b,z⟫_ℂ‖^2 ≤ ‖a‖^2 * ‖z‖^2 := by
  let y := ⟪a,z⟫_ℂ • a + ⟪b,z⟫_ℂ • b
  let r := ‖⟪a,z⟫_ℂ‖^2 + ‖⟪b,z⟫_ℂ‖^2
  have v : 0 ≤ r := by unfold r; positivity
  have m : ⟪y,z⟫_ℂ = (r:ℂ) := by
    dsimp only [y,r]
    rw [inner_add_left,inner_smul_left,inner_smul_left,Complex.conj_mul',
      Complex.conj_mul',Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
  have t : ‖y‖^2 = r * ‖a‖^2 := by
    dsimp only [y,r]
    rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
      (by rw [inner_smul_left,inner_smul_right,h,mul_zero,mul_zero]),
      norm_smul,norm_smul,k]
    ring
  have u := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm y z (𝕜 := ℂ)) 2
  rw [m,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg v,mul_pow,t,
    mul_assoc r,sq r] at u
  rcases v.eq_or_lt with e|e
  · change r ≤ _
    rw [← e]
    positivity
  exact le_of_mul_le_mul_left u e

#print axioms XuGap.paired_bessel
end XuGap
