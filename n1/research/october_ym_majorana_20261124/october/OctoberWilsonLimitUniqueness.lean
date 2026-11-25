-- SPDX-License-Identifier: Apache-2.0
import WilsonBridge

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills Filter MeasureTheory
open scoped Topology

/-- Two public Wilson limits on volume orders with a common cofinal
    subsequence agree pointwise at every separated configuration on which
    both raw kernels are continuous. -/
theorem public_wilson_limit_unique {g : GaugeGroup} (C : WilsonFamily g)
    (p q : ℕ → ℕ) (f h : ℕ → ℕ) (hf : Tendsto f atTop atTop) (hh : Tendsto h atTop atTop)
    (same : ∀ᶠ k in atTop, p (f k) = q (h k))
    {K L : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}
    (left : C.Converges p K) (right : C.Converges q L)
    {n : ℕ} (v : Fin n → C.Token)
    (lc : ContinuousOn (K v) (WilsonFamily.separated n))
    (rc : ContinuousOn (L v) (WilsonFamily.separated n)) :
    Set.EqOn (K v) (L v) (WilsonFamily.separated n) := by
  apply (YM.Test.unique_kernel lc rc).mp
  intro t
  obtain ⟨suitable,X,meshX,volX⟩ := left n v t
  obtain ⟨_,Y,meshY,volY⟩ := right n v t
  have rows : (fun k => X (p (f k))) =ᶠ[atTop] (fun k => Y (q (h k))) := by
    filter_upwards [hf.eventually suitable,same] with k good eqn
    rw [← eqn]
    exact tendsto_nhds_unique (meshX _ good) (meshY _ good)
  exact tendsto_nhds_unique ((volX.comp hf).congr' rows) (volY.comp hh)

end OctoberRecovery
#print axioms OctoberRecovery.public_wilson_limit_unique
