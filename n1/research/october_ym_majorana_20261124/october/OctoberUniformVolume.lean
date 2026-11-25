-- SPDX-License-Identifier: Apache-2.0
import OctoberDeterminantVolumeLimit
import OctoberFundedColor

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.PhysicalNext.Repeat.Legato Filter Finset
open scoped Topology BigOperators

/-- A single infinite-volume coefficient at each step controls the full
    finite-interval sum in absolute units, uniformly in the interval, colors
    and physical periods. The infrared period and ultraviolet cutoffs may
    be taken to their limits at unrelated rates. -/
theorem uniform_volume_intervals {G : Gauge} (hG : G.Simple) (R : Run G) :
    let S := R.family.S
    ∃ (α : ℕ → ℝ) (E : ℝ), 0 ≤ E ∧
      (∀ s (i : G.ColorIndex), Tendsto (fundedTransverseSlope R i s) atTop (𝓝 (α s))) ∧
      (∀ (m n p : ℕ) (i : ℕ → G.ColorIndex) (k : ℕ → ℕ), (∀ s, p ≤ k s) →
        |(∑ s ∈ Ico m n, fundedTransverseSlope R (i s) s (k s)) - ∑ s ∈ Ico m n, α s| ≤
          E / ((S.period p).val:ℝ)^2) := by
  intro S
  have dim : 0 < G.lieDim := by
    rw [Gauge.lieDim,← G.colorIso.finrank_eq]
    haveI := hG.nontrivial_color
    exact Module.finrank_pos
  let ref : G.ColorIndex := ⟨0,dim⟩
  obtain ⟨E,nonneg,vol⟩ := determinant_volume_limit R
  obtain ⟨α,rows,uniform,_⟩ := vol (fun _ => ref)
  refine ⟨α,E,nonneg,fun s i => (rows s).congr (fun k => funded_transverse_color hG R s k ref i),?_⟩
  intro m n p i k floor
  obtain ⟨summable,bounded⟩ := uniform p k floor
  simp_rw [funded_transverse_color hG R _ _ (i _) ref]
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans bounded)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.uniform_volume_intervals
