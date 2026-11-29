-- SPDX-License-Identifier: Apache-2.0
import OctoberOutputComparison

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson

/-- Four ordered fiber means, after separate positive reweighting of each history. -/
theorem ward_cross_margin {c h C H A B D E b ε : ℝ}
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : 0 ≤ b) (hodds : c*H ≤ 2*(h*C))
    (hA : ε ≤ A) (hB : ε-b ≤ B) (hD : ε+2*b ≤ D) (hE : ε ≤ E) :
    ε*((c+h)*(C+H)) ≤ c*C*A+c*H*B+h*C*D+h*H*E := by
  have a := mul_le_mul_of_nonneg_left hA (mul_nonneg hc hC)
  have x := mul_le_mul_of_nonneg_left hB (mul_nonneg hc hH)
  have y := mul_le_mul_of_nonneg_left hD (mul_nonneg hh hC)
  have e := mul_le_mul_of_nonneg_left hE (mul_nonneg hh hH)
  have t := mul_le_mul_of_nonneg_left hodds hb
  linarith only [a, x, y, e, t]

/-- Relative cold/hot weights after the same October step at two different outputs. -/
theorem october_two_atom_odds {c f : Side} (S : StepData c f) {G : Gauge}
    (β : ℝ) (U T : Config G f) (V W : Config G c)
    (d : Edge (Site c) → ℝ)
    (hVW : ∀ e (q : G.El), -β * S.kernel.penalty * G.price (V e * q⁻¹) ≤
      d e + -β * S.kernel.penalty * G.price (W e * q⁻¹))
    (hWV : ∀ e (q : G.El), -β * S.kernel.penalty * G.price (W e * q⁻¹) ≤
      d e + -β * S.kernel.penalty * G.price (V e * q⁻¹))
    (hbudget : Real.exp (∑ e, d e) * Real.exp (∑ e, d e) ≤ 2) :
    S.density β U V * S.density β T W ≤ 2*(S.density β T V * S.density β U W) := by
  have a := density_output_le S β U V W d hVW
  have b := density_output_le S β T W V d hWV
  have k := mul_le_mul a b (recovered_density_positive S β T W)
    (mul_nonneg (Real.exp_pos _).le (recovered_density_positive S β U W))
  calc
    _ ≤ _ := k
    _ = (Real.exp (∑ e, d e) * Real.exp (∑ e, d e)) *
        (S.density β T V * S.density β U W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget
      (mul_nonneg (recovered_density_positive S β T V) (recovered_density_positive S β U W))

#print axioms ward_cross_margin
#print axioms october_two_atom_odds
end OctoberRecovery
