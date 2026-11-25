-- SPDX-License-Identifier: Apache-2.0
import OctoberTunedPlaquette
import OctoberWilsonScaleLimits

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson YM.RG YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open MeasureTheory Filter
open scoped Topology

/-- The leading free energy and the nonzero inverse-coupling plaquette scale
    hold for every sequence of successful trials, uniformly in the moving
    period, coarse target, and chosen microscopic positive face. -/
theorem tuned_wilson_pressure_scale {G : Gauge} {R : Run G} (T : Campaign R) :
    ∃ c : ℝ, 0<c ∧ ∀ (N p : ℕ → ℕ) (Z : ∀ q, Muse.Contest (N q) (p q) T.L),
      Tendsto N atTop atTop →
      let n := fun q => R.family.S.side (N q) (p q)
      let β := fun q => ((Z q).trail (N q)).beta
      Tendsto (fun q => Real.log (partition G (n q) (β q)) /
        (6*((n q).val:ℝ)^4*Real.log (β q))) atTop (𝓝 (-(G.lieDim:ℝ)/4)) ∧
      ∀ P : ∀ q, Face (Per (n q)), ∀ᶠ q in atTop,
        c ≤ β q*(∫ U, G.price (faceValue U (P q)) ∂law G (n q) (β q)) ∧
        β q*(∫ U, G.price (faceValue U (P q)) ∂law G (n q) (β q)) ≤
          3+Real.log (Push.Corrected.multiplier G (1/4)) := by
  obtain ⟨c,hc,lower⟩ := wilson_rescaled_plaquette_lower T.gains.SimpleR
  refine ⟨c,hc,?_⟩
  intro N p Z cut n β
  obtain ⟨grows,sides,logSize⟩ := tuned_wilson_geometry T N p Z cut
  refine ⟨wilson_free_energy_leading G n β sides grows,?_⟩
  intro P
  have weak := (tuned_wilson_plaquette T N p Z P cut).1 1 zero_lt_one
  filter_upwards [lower n β sides grows logSize P,weak] with q lo hi
  exact ⟨lo,hi.trans_eq (by ring)⟩

end OctoberRecovery
#print axioms OctoberRecovery.tuned_wilson_pressure_scale
