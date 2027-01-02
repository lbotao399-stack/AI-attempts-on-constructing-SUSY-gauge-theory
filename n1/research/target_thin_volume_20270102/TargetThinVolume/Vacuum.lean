import TargetThinVolume.Majorant

/-! Keep the single unnormalized denominator through coefficient extraction. The unmarked normalization and the per-cell excess can be arbitrarily correlated before this comparison. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
variable {C I : Type} [Fintype C] {m : ℕ} {r : ℝ} {d : Finset (Fin k) → ℝ}
  {G : I → C → Finset (Fin k)} {F : I → C → Finset (Fin m)}
  {A S : Finset I}
variable {α : I → ℝ} {z : Finset I → ℂ} {U b : ℝ}
def perCell (k m : ℕ) (w ρ r M U b : ℝ) : ℝ :=
  U * Real.exp b / base k m w ρ r M

theorem normalized (h : ready d w) (p : 0 < ρ) (t : 0 < r) (e : 1 ≤ M)
    (a : ∀ i ∈ A, 0 ≤ α i) (u : 0 ≤ U) {Z : ℂ} (v : Z ≠ 0)
    (l : ∀ S ∈ A.powerset, z S ≠ 0 → exactCover S G ∧ exactCover S F ∧
      ‖z S‖ ≤ (‖Z‖ * U ^ Fintype.card C) * ∏ i ∈ S, α i)
    (c : (∑ i ∈ A, α i * cost d ρ r M G F i) ≤ Fintype.card C * b) :
    ‖(∑ S ∈ A.powerset, z S) / Z‖ ≤ perCell k m w ρ r M U b ^ Fintype.card C := by
  have v' := norm_pos_iff.mpr v
  have z' := base_pos k m w p t e
  have y := (majorant h p.le t.le e a (mul_nonneg v'.le (pow_nonneg u _)) l).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr c) (mul_nonneg v'.le (pow_nonneg u _)))
  rw [Real.exp_nat_mul] at y
  rw [norm_div,perCell,div_pow,mul_pow,le_div_iff₀ (pow_pos z' _),div_mul_eq_mul_div,
    div_le_iff₀ v']
  convert y using 1
  ring

end
end TargetThinVolume

#print axioms TargetThinVolume.perCell
#print axioms TargetThinVolume.normalized
