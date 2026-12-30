import XuGap.WardGramAbsolute
import XuGap.WardGramSolve

/-!
# Vacuum-relative bounds in the physical slot order

An exact lift of each source by the kinetic operator is sufficient.
The mass cost is used only when replacing the individual norms by a
common estimate.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
attribute [local instance] slot_nonzero

theorem lifted (ha : gaugeDensity β U ≠ 0)
    (g : Fin k → Slot n → ℂ) (hg : ∀ j, g j ᵥ* majoranaMatrix U m = f j) :
    ‖fieldWord U m k f‖ ≤ ‖vacuum U m‖ *
      ∏ j, Real.sqrt (len (f j) * len (g j)) := by
  have ht : changeRows (kernel U m) (orderRows g) = orderRows f := by
    have h := change_ordered (majoranaMatrix U m) g
    simp only [hg] at h
    exact h.symm
  have h := equation_bound (kernel U m) (orderRows g) (slot_even _) (skew_majorana β U m ha)
  rw [value,ht] at h
  simp only [orderRows,len_order] at h
  exact h

theorem relative (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) (ht : m ≤ 1) :
    ‖fieldWord U m k f‖ ≤ ‖vacuum U m‖ * ∏ j, (Real.sqrt m⁻¹ * len (f j)) := by
  have h := solved_uniform (kernel U m) (orderRows f) (slot_even _) (skew_majorana β U m ha)
    (kernel_unit β U m e ha hm) (inverse_bound β U m e ha hm ht)
  simp only [orderRows,len_order] at h
  exact h

#print axioms XuGap.WardGram.lifted
#print axioms XuGap.WardGram.relative

end XuGap.WardGram
