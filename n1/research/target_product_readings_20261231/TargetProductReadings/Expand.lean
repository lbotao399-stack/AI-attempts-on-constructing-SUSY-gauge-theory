import TargetProductReadings.BareSlots
import TargetProductReadings.OrderedExpansion

/-! Expansion of the ordered smeared word with the exact power of the regulator spacing. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

theorem insertions_eq (a : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field)
    (f : Fin k → Space → ℂ) (U : GaugeField (N*2)) :
    insertions (N := N) a Z l f U = ∑ x : Fin k → Lattice N,
      markWeight a f x • rawWord Z l x U := by
  unfold insertions smear
  rw [expand_slots (fun i x => ((a:ℂ)^4 * f i (position a x)) •
    marked Z (l i) (N := N) x U)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [scalar_slots (fun i => (a:ℂ)^4 * f i (position a (x i)))
    (fun i => marked Z (l i) (x i) U),markWeight_eq]
  rfl

end
end TargetReconstruction.UniformOrder
