-- SPDX-License-Identifier: Apache-2.0
import OctoberShootingEnergy
import OctoberWilsonPositiveVariance

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson YM.RG YM.FullVolume YM.FullVolume.Final YM.PhysicalNext.Repeat
open YM.PhysicalNext.Repeat.Legato MeasureTheory

/-- Raising the coarse shooting target strictly raises the unique successful
    bare input, and strictly lowers both total and single-plaquette means. -/
theorem successful_wilson_energy_strict_order {G : Gauge} {R : Run G} {T : Campaign R}
    (winter : T.Winter) {p N : ℕ} (Y : Arc T.L.tunes p N 0) {b c : nearby R.alloy.B.a}
    (ordered : b < c) {β γ : ℝ} (lo : successful T p N b β) (hi : successful T p N c γ) :
    let n := R.family.S.side N p
    β < γ ∧ (∫ U, energy U ∂law G n γ) < (∫ U, energy U ∂law G n β) ∧
      ∀ q : Face (Per n), (∫ U, G.price (faceValue U q) ∂law G n γ) <
        (∫ U, G.price (faceValue U q) ∂law G n β) := by
  intro n
  have order := (successful_wilson_energy_order winter Y ordered lo hi).1
  have total := wilson_mean_energy_strictAnti T.gains.SimpleR n order
  refine ⟨order,total,fun q => ?_⟩
  rw [wilson_mean_single_face,wilson_mean_single_face]
  have side : (0 : ℝ) < n.val := by exact_mod_cast n.property
  exact div_lt_div_of_pos_right total (by positivity)

end OctoberRecovery
#print axioms OctoberRecovery.successful_wilson_energy_strict_order
