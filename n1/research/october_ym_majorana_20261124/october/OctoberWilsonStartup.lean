-- SPDX-License-Identifier: Apache-2.0
import OctoberMeasuredSlope
import YM.Extra.WILSON_STARTUP.Match
import YM.Push.STATIONARY_UNIFORM.Wilson

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Wilson YM.Lattice YM.RG YM.Precision YM.Exterior YM.Stationary YM.Stationary.Audience
open YM.WilsonStartup.Design YM.Push.Uniform Filter
open scoped Topology

/-- The October top-scale prescription supplies all bed, path and symmetry
    hypotheses for the finite-volume measurement on any fixed startup clip. -/
theorem startup_wilson_slope (G : Gauge) (h : G.Simple) (p : Clip) (hp : p.direct ≤ 1)
    (L : ℕ → Side) (large : Tendsto (fun s => (L s).val) atTop atTop)
    (m : ℕ → ℕ → Side) (hm : ∀ s, Tendsto (fun k => (m s k).val) atTop atTop)
    (i : ℕ → G.ColorIndex) :
    let sample := fun s k =>
      let P := PoleTest p (top G p) (inch (L s)) (n:=m s k)
      ((transverseMode P (i s) 2 - 2 * transverseMode P (i s) 1 + transverseMode P (i s) 0) /
        ((2 * Real.pi / (m s k).val : ℝ) : ℂ)^2).re
    ∃ α : ℕ → ℝ, (∀ s, Tendsto (sample s) atTop (𝓝 (α s))) ∧
      Tendsto (fun s => α s / Real.log (L s).val) atTop (𝓝 (-G.slopeConstant)) ∧
      ∃ k₀ : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ᶠ s in atTop, k₀ s ≤ k s) →
        Tendsto (fun s => sample s (k s) / Real.log (L s).val) atTop (𝓝 (-G.slopeConstant)) := by
  obtain ⟨A,hA,bounds⟩ := bound_arbitrary p G hp 1 zero_lt_one
  exact measured_wilson_slope G h 1 1 1 1 1 A zero_lt_one zero_lt_one zero_le_one
    zero_le_one zero_lt_one hA.le L large m hm (fun _ => bed p) (fun _ => p)
    (fun _ => top G p) (fun _ => 0) (fun _ => bounds A le_rfl 0 le_rfl)
    (fun _ => attached p) (fun _ => spike_strip 1 1 1 (by simp)) (fun _ => hp)
    (fun _ n => level p hp n le_rfl le_rfl) (fun _ _ => top_sworn p hp) i

/-- With unit direct coefficient the determinant in both published
    prescriptions uses the Wilson energy Hessian at every background. -/
theorem direct_determinant {G : Gauge} {n : Side} (p : Clip) (hp : p.direct = 1)
    (μ : ℝ) (U : Config G n) :
    let H := damage (pocket _) (fun y : Link G n => Wilson.energy (input G n y * U)) 0
    let value := (1/2 : ℝ) * Real.log (H + mail U * (mail U).transpose + brigadeM (cannon μ U)).det -
      Real.log (grenade μ U).det
    fineMag U p (top G p) μ = value ∧ fineMag U p (wil G) μ = value := by
  intro H value
  have start (V : Config G n) : mainTerm p (top G p) V = Wilson.energy V := by
    rw [main_top p V hp.le]
    simp [diff,bulk,hp]
  have direct (V : Config G n) : mainTerm p (wil G) V = Wilson.energy V := initial_main hp V
  have eqBurn (R : PathData G) (energy_eq : ∀ V : Config G n, mainTerm p R V = Wilson.energy V) :
      burn p R U = fun y => Wilson.energy (input G n y * U) := funext fun _ => energy_eq _
  constructor
  · simp only [fineMag,rankAux,flare,eqBurn _ start,H,value]
  · simp only [fineMag,rankAux,flare,eqBurn _ direct,H,value]

end OctoberRecovery.Stationary

#print axioms OctoberRecovery.Stationary.startup_wilson_slope
#print axioms OctoberRecovery.Stationary.direct_determinant
