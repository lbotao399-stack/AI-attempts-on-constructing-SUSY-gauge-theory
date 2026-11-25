-- SPDX-License-Identifier: Apache-2.0
import OctoberContinuousRegulator
import OctoberFundedColor

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Precision YM.Wilson YM.Stationary YM.Stationary.Audience
open YM.Push.Uniform Filter
open scoped Topology

/-- The finite measured bare coefficient at a real regulator, on any positive
    torus of side at least four. The two constants precede all parameter choices. -/
theorem finite_regulated_log {G : Gauge} (hG : G.Simple) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 < D ∧ ∀ (n : Side) (p : Clip) (R : PathData G),
      (∀ j ≤ 4, SameJet j (mainTerm p R ∘ (represent (n:=n))) (energy ∘ represent)) →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ i : G.ColorIndex, 4 ≤ n.val →
      let P := PoleTest (n:=n) p R μ
      |((transverseMode P i 2 - 2*transverseMode P i 1 + transverseMode P i 0) /
        ((2*Real.pi/n.val:ℝ):ℂ)^2).re + G.slopeConstant * Real.log μ⁻¹| ≤
        B + D / ((n.val:ℝ)^2 * μ^8) := by
  obtain ⟨σ,A,H,hσ,_,fees,grey,awards⟩ := bare_wilson_awards G
  obtain ⟨b,K,hb,hK,strip⟩ := bare_two_leg_strip hσ fees grey
  obtain ⟨B,_,hB,_,logarithm⟩ := wilson_real_regulator hG hσ fees grey
  let D := (5120/3:ℝ)*Real.pi^2*K/b^4
  refine ⟨B,D,hB,by dsimp only [D]; positivity,?_⟩
  intro n p R peak μ pos small i side P
  have regular := (determinant_jets_of_peak p R peak μ pos).left.analyticAt
  have grid := finite_mesh_slope_quadratic (awards n p R peak μ pos) regular (strip μ pos small) i side
  let α := alphaPay i (profitable (amena μ G H.cast))
  let reading := ((transverseMode P i 2 - 2*transverseMode P i 1 + transverseMode P i 0) /
        ((2*Real.pi/n.val:ℝ):ℂ)^2).re
  have price : |reading - α| ≤ D / ((n.val:ℝ)^2 * μ^8) := by
    apply grid.trans_eq
    dsimp only [D]
    field_simp
  calc
    |reading + G.slopeConstant * Real.log μ⁻¹| =
      |(α + G.slopeConstant * Real.log μ⁻¹) + (reading - α)| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add (logarithm μ pos small i).1 price)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.finite_regulated_log
