-- SPDX-License-Identifier: Apache-2.0
import OctoberShootingOrder
import OctoberWilsonFaceResponse

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson YM.RG YM.FullVolume YM.FullVolume.Final YM.PhysicalNext.Repeat
open YM.PhysicalNext.Repeat.Legato Set MeasureTheory ProbabilityTheory

/-- At any two ordered coarse targets on the retained shooting interval,
    the successful bare inputs are strictly ordered and the physical Wilson
    means of the total action and of every single positive face are antitone. -/
theorem successful_wilson_energy_order {G : Gauge} {R : Run G} {T : Campaign R}
    (winter : T.Winter) {p N : ℕ} (Y : Arc T.L.tunes p N 0) {b c : nearby R.alloy.B.a}
    (ordered : b < c) {β γ : ℝ} (lo : successful T p N b β) (hi : successful T p N c γ) :
    let n := R.family.S.side N p
    β < γ ∧ (∫ U, energy U ∂law G n γ) ≤ (∫ U, energy U ∂law G n β) ∧
      ∀ q : Face (Per n), (∫ U, G.price (faceValue U q) ∂law G n γ) ≤
        (∫ U, G.price (faceValue U q) ∂law G n β) := by
  intro n
  obtain ⟨e,_,success⟩ := bare_shooting_order winter Y
  have inverse : β < γ := by
    rw [(success b β).mp lo,(success c γ).mp hi]
    exact e.symm.strictMono ordered
  have total := wilson_mean_energy_antitone G n inverse.le
  refine ⟨inverse,total,fun q => ?_⟩
  rw [wilson_mean_single_face,wilson_mean_single_face]
  exact div_le_div_of_nonneg_right total (by positivity)

end OctoberRecovery
#print axioms OctoberRecovery.successful_wilson_energy_order
