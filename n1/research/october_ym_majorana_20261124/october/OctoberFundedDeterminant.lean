-- SPDX-License-Identifier: Apache-2.0
import OctoberBareWilsonSlope
import OctoberCouplingStep
import YM.Independent.ConstructionRun
import YM.Planned.CALIBRATED_MIXED_HISTORY.Bridge

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Precision YM.Stationary YM.Stationary.Audience
open YM.Push.Uniform YM.PhysicalNext.Repeat.Legato Filter
open scoped Topology

/-- The literal path selected for the finest level of any October run
    produces the bare Wilson transverse coefficient on every original torus. -/
theorem selected_transverse_exact {G : Gauge} (R : Run G) (N k : ℕ)
    (μ : ℝ) (hμ : 0 < μ) (i : G.ColorIndex) (j : ℕ) :
    let n := R.family.S.side N k
    let p := (R.alloy.B.a.params N).clip
    transverseMode (PoleTest (n:=n) p (R.alloy.B.kin.path N N) μ) i j =
      transverseMode (PoleTest (n:=n) firstClip (wil G) μ) i j := by
  intro n p
  have jets := determinant_jets_of_peak (n:=n) p (R.alloy.B.kin.path N N)
    (R.alloy.B.support.peak N k) μ hμ
  simp only [transverseMode,noteAt,beat,jets.jets 2 le_rfl]

/-- At the actual last blocking step of the funded run, the determinant
    measurement and finite inverse-coupling increment cancel after division
    by the logarithmic block width, on the same sequence of finite tori. -/
theorem funded_determinant_running {G : Gauge} (h : G.Simple) {b : ℝ} (hb : 0 < b)
    (i : ℕ → G.ColorIndex) :
    let R := Independent.fundedRun h hb
    let C := R.family
    let sample := fun s k =>
      let n := C.S.side (s+1) k
      let P := PoleTest (n:=n) (R.alloy.B.a.params (s+1)).clip
        (R.alloy.B.kin.path (s+1) (s+1)) (inch (C.S.block s))
      ((transverseMode P (i s) 2 - 2 * transverseMode P (i s) 1 + transverseMode P (i s) 0) /
        ((2 * Real.pi / n.val : ℝ) : ℂ)^2).re
    ∃ α : ℕ → ℝ, (∀ s, Tendsto (sample s) atTop (𝓝 (α s))) ∧
      Tendsto (fun s => α s / Real.log (C.S.block s).val) atTop (𝓝 (-G.slopeConstant)) ∧
      ∃ k₀ : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ᶠ s in atTop, k₀ s ≤ k s) →
        Tendsto (fun s => sample s (k s) / Real.log (C.S.block s).val) atTop (𝓝 (-G.slopeConstant)) ∧
        Tendsto (fun s => (C.path.β (s+1) (k s) (s+1) - C.path.β (s+1) (k s) s +
          sample s (k s)) / Real.log (C.S.block s).val) atTop (𝓝 0) := by
  intro R C sample
  have grows : Tendsto (fun s => (C.S.block s).val) atTop atTop := by
    apply tendsto_atTop.mpr
    intro l
    filter_upwards [(Planned.CalibratedMixedHistory.Bridge.reach C.path.levels).eventually_ge_atTop (l:ℝ)]
      with s hs
    exact_mod_cast hs
  have measure := bare_wilson_slope G h C.S.block grows (fun s => C.S.side (s+1))
    (fun s => RG08.Flat.mesh_sides _ _) i
  have transfer (s k : ℕ) :
      sample s k =
        let n := C.S.side (s+1) k
        let P := PoleTest (n:=n) firstClip (wil G) (inch (C.S.block s))
        ((transverseMode P (i s) 2 - 2 * transverseMode P (i s) 1 + transverseMode P (i s) 0) /
          ((2 * Real.pi / n.val : ℝ) : ℂ)^2).re := by
    dsimp only [sample]
    simp only [selected_transverse_exact R (s+1) k _ (inch_pos _)]
  obtain ⟨α,per,whole,k₀,diagonal⟩ := measure
  refine ⟨α,fun s => (per s).congr (fun k => (transfer s k).symm),whole,k₀,fun k eligible => ?_⟩
  have detLimit := (diagonal k eligible).congr (fun s => congrArg
    (fun x : ℝ => x / Real.log (C.S.block s).val) (transfer s (k s)).symm)
  have cost := finite_running_windows C R.makes (Shoot.Drifting.pay R.alloy.B.valid) id
    (fun s => s+1) (fun s => s+1) k tendsto_id (fun _ => Nat.lt_succ_self _) (fun _ => le_rfl)
  have gap (s:ℕ) : C.S.scale (s+1) - C.S.scale s = Real.log (C.S.block s).val := by
    rw [Schedule.scale_succ]; ring
  simp only [id_eq,gap] at cost
  exact ⟨detLimit,by simpa only [add_div,add_neg_cancel] using cost.add detLimit⟩

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.selected_transverse_exact
#print axioms OctoberRecovery.Stationary.funded_determinant_running
