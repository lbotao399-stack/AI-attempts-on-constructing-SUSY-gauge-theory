import D4Bridge.LinearRepair
import D4Bridge.DecayingSpan

/-! The same linear correction works for the entire radial curve. Each scalar test may use its own decay exponent. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
theorem repair_tail {ι : Type} {W : Submodule ℂ U} [FiniteDimensional ℂ W]
    {L : ι → U →ₗ[ℂ] ℂ} {x : ℝ → U}
    (h : ∀ i ∈ sensors W L, exponentialTail (fun t => L i (x t))) :
    (fun t => x t - repairMap W L (x t)) ∈ decayingSpan U := by
  let a := (sensor_repair W L).choose
  have cols (y : sensors W L → ℂ) :
      a y = ∑ j, y j • a (Pi.single j 1) := by
    have t : y = ∑ j, y j • (Pi.single j 1 : sensors W L → ℂ) := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    simpa only [map_sum,map_smul] using congrArg a t
  have e : (fun t => x t - repairMap W L (x t)) =
      ∑ j : sensors W L, fun t => L j.1 (x t) • a (Pi.single j 1) := by
    funext t
    simp only [Finset.sum_apply]
    change x t - (x t - a (fun i => L i.1 (x t))) = _
    rw [sub_sub_cancel]
    exact cols _
  rw [e]
  exact (decayingSpan U).sum_mem fun j _ => decaying_column (h _ j.2) _

#print axioms XuGap.NativeSchwartz.repair_tail
end XuGap.NativeSchwartz
