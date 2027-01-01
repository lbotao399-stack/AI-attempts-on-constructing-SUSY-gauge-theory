import TargetProductPeriods.BoxImages
import TargetProductPeriods.RawData
import TargetProductPeriods.OriginalClose

/-! Clear the exact denominator in the estimates on each compact box and in the target errors. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {D : Box k} {u : Factors k} {P : Path c N a β Z}

theorem raw_order_iff (P : Path c N a β Z) (h : Separated D) :
    RawOrder P l D ↔ ProductOrder (latticeForm c N a β Z l) D := by
  unfold RawOrder ProductOrder ProductTail
  apply exists_congr
  intro s
  apply eventually_congr
  filter_upwards [P.box_images h] with m hm
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  apply eventually_congr
  filter_upwards [hm] with n hn
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  rw [← relative_bound _ P.cutoff,hn u hu l]

theorem raw_error_iff (P : Path c N a β Z) (hu : Cuts u) {z : ℂ} :
    RawError P l u z ↔ Close (latticeForm c N a β Z l) (Boundary.tensor u) z := by
  obtain ⟨D,h,hi⟩ := hu
  unfold RawError Close
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro _
  apply eventually_congr
  filter_upwards [P.box_images h] with m hm
  apply eventually_congr
  filter_upwards [hm] with n hn
  rw [← relative_error _ P.cutoff,hn u hi l,dist_eq_norm]

end
end TargetReconstruction.UniformOrder
