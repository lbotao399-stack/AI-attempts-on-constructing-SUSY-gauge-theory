import RoughHarmonic.Sobolev
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A critical link multiplier, with the literal periodic shift
-/
namespace RoughHarmonic
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H]

theorem rotate_forward (n : ℕ) : Forward (finRotate (n+1)) := by
  intro j
  exact finRotate_of_lt j.isLt

theorem fourth_weight {I : Type*} [Fintype I] (v b : I → ℝ) (M η : ℝ)
    (hv : ∑ i, v i ^ 4 ≤ M ^ 4) (hb : ∑ i, b i ^ 4 ≤ η ^ 4) :
    ∑ i, (b i * v i) ^ 2 ≤ (η*M)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => b i ^ 2) (fun i => v i ^ 2)
  have h₁ : ∑ i, (b i ^ 2)^2 ≤ η ^ 4 := by
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hb
    exact le_of_eq (by ring)
  have h₂ : ∑ i, (v i ^ 2)^2 ≤ M ^ 4 := by
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hv
    exact le_of_eq (by ring)
  simp only [mul_pow (b _) (v _)]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (sq_nonneg _)
  refine h.trans ?_
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

/-- A site multiplier paid from the fourth-power budget and a covariant
energy estimate. The output is the squared counting norm. -/
theorem critical_multiplier (u : Grid n → H) (b : Grid n → ℝ) (η g : ℝ)
    (hb : ∑ x, b x ^ 4 ≤ η ^ 4) (hg : 0 ≤ g)
    (ht : ∀ e, IsAxis e → ∃ T : Transverse n → Axis n → H → H,
      (∀ t i v, ‖T t i v‖ = ‖v‖) ∧ covariantEnergy (finRotate (n+1)) u e T ≤ g ^ 2) :
    ∑ x, (b x * ‖u x‖)^2 ≤
      (η * (Real.sqrt (∑ x, ‖u x‖ ^ 2) / (n+1 : ℝ) + 3*g))^2 :=
  fourth_weight (fun x => ‖u x‖) b _ η
    (covariant_sobolev _ (rotate_forward n) u g hg ht) hb

end RoughHarmonic

#print axioms RoughHarmonic.rotate_forward
#print axioms RoughHarmonic.fourth_weight
#print axioms RoughHarmonic.critical_multiplier
