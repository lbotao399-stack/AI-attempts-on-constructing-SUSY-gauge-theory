-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonGerms
import SU2Ideal

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Stationary YM.Stationary.Audience YM.Push.Uniform
open YM.WilsonStartup.Design YM.Next.Foundations Filter
open scoped Topology

/-- The regulated bare Wilson Hessian and ghost determinant yield the pure
    logarithmic slope on the finite-torus transverse measurement. -/
theorem bare_wilson_slope (G : Gauge) (h : G.Simple)
    (L : ℕ → Side) (large : Tendsto (fun s => (L s).val) atTop atTop)
    (m : ℕ → ℕ → Side) (hm : ∀ s, Tendsto (fun k => (m s k).val) atTop atTop)
    (i : ℕ → G.ColorIndex) :
    let sample := fun s k =>
      let P := PoleTest firstClip (wil G) (inch (L s)) (n:=m s k)
      ((transverseMode P (i s) 2 - 2 * transverseMode P (i s) 1 + transverseMode P (i s) 0) /
        ((2 * Real.pi / (m s k).val : ℝ) : ℂ)^2).re
    ∃ α : ℕ → ℝ, (∀ s, Tendsto (sample s) atTop (𝓝 (α s))) ∧
      Tendsto (fun s => α s / Real.log (L s).val) atTop (𝓝 (-G.slopeConstant)) ∧
      ∃ k₀ : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ᶠ s in atTop, k₀ s ≤ k s) →
        Tendsto (fun s => sample s (k s) / Real.log (L s).val) atTop (𝓝 (-G.slopeConstant)) := by
  have witness := startup_wilson_slope G h firstClip (by rfl) L large m hm i
  simpa only [startup_transverse_exact firstClip (by rfl) _ (inch_pos _)] using witness

/-- The same finite-torus calculation in the defining SU(2) representation,
    with the recovered simplicity proof and trace Casimir. -/
theorem su2_bare_wilson_slope
    (L : ℕ → Side) (large : Tendsto (fun s => (L s).val) atTop atTop)
    (m : ℕ → ℕ → Side) (hm : ∀ s, Tendsto (fun k => (m s k).val) atTop atTop)
    (i : ℕ → SUtwo.ColorIndex) :
    let sample := fun s k =>
      let P := PoleTest firstClip (wil SUtwo) (inch (L s)) (n:=m s k)
      ((transverseMode P (i s) 2 - 2 * transverseMode P (i s) 1 + transverseMode P (i s) 0) /
        ((2 * Real.pi / (m s k).val : ℝ) : ℂ)^2).re
    ∃ α : ℕ → ℝ, (∀ s, Tendsto (sample s) atTop (𝓝 (α s))) ∧
      Tendsto (fun s => α s / Real.log (L s).val) atTop (𝓝 (-(11 / (3 * Real.pi ^ 2)))) ∧
      ∃ k₀ : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ᶠ s in atTop, k₀ s ≤ k s) →
        Tendsto (fun s => sample s (k s) / Real.log (L s).val) atTop (𝓝 (-(11 / (3 * Real.pi ^ 2)))) := by
  simpa only [YM.OctoberReview.su2_slope_constant] using
    bare_wilson_slope SUtwo SU2.defining_lie_simple L large m hm i

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_wilson_slope
#print axioms OctoberRecovery.Stationary.su2_bare_wilson_slope
