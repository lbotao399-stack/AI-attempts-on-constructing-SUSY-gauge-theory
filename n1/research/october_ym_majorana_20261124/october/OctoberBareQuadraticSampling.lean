-- SPDX-License-Identifier: Apache-2.0
import OctoberBareTwoLegStrip
import OctoberSecondOrderSlope
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Wilson YM.RG YM.Precision YM.Stationary YM.Stationary.Audience

/-- Every top Wilson path with its four matching jets has the same infinite-volume
coefficient and uniform finite-side error at most D/(n² μ⁸). -/
theorem bare_wilson_quadratic_sampling (G : Gauge) :
    ∃ (H : Jar G) (D : ℝ), H.grey ∧ 0 < D ∧ ∀ (n : Side) (p : Clip) (R : PathData G),
      (∀ j ≤ 4, SameJet j (mainTerm p R ∘ (represent (n:=n))) (Wilson.energy ∘ represent)) →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ i : G.ColorIndex, 4 ≤ n.val →
      let P := PoleTest (n:=n) p R μ
      |((transverseMode P i 2-2*transverseMode P i 1+transverseMode P i 0) /
        ((2*Real.pi/n.val:ℝ):ℂ)^2).re - alphaPay i (profitable (amena μ G H.cast))| ≤
        D / ((n.val:ℝ)^2*μ^8) := by
  obtain ⟨σ,M,H,hσ,_,fees,grey,awards⟩ := bare_wilson_awards G
  obtain ⟨b,K,hb,hK,f⟩ := bare_two_leg_strip hσ fees grey
  refine ⟨H,(5120/3:ℝ)*Real.pi^2*K/b^4,grey,by positivity,?_⟩
  intro n p R matchJets μ hμ small i side
  have regular := (determinant_jets_of_peak p R matchJets μ hμ).left.analyticAt
  have h := finite_mesh_slope_quadratic (awards n p R matchJets μ hμ) regular (f μ hμ small) i side
  apply h.trans_eq
  field_simp

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_wilson_quadratic_sampling
