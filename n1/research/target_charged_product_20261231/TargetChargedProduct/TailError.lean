import TargetChargedProduct.Tangent
import TargetChargedProduct.Levels

/-! From an entrywise estimate on the entire block to the interval limit. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

theorem first_late : Tendsto Interval.first late atTop :=
  tendsto_comap

theorem mix_limit {A : ℕ → Plane} {m : ℕ → ℝ} {s : Scales} {x K : ℝ}
    (h : ∀ᶠ i in atTop, ∀ q, ∀ e : i ≤ q, ∀ j k,
      ‖comparison A m ⟨i,q,e⟩ j k - (1 : Plane) j k‖ ≤ K / referenceSize s x i) :
    Tendsto (comparison A m) late (𝓝 1) := by
  have z := ((tendsto_const_nhds (x := K)).div_atTop (size_limit s x)).comp first_late
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro k
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ z
  rw [uniform]
  exact h.mono fun i hi q e => hi q e j k

end
end TargetReconstruction.ShortTest.Charged
