import TargetProductReadings.SmearedWinding

/-! Field signs pass through the same mixing rows by the target parity constraint. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

theorem through_block {Z : Matrix Paper.Field Paper.Field ℂ}
    (h : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (d : ℝ) (l j : Paper.Field) (f : Space → ℂ) (y : Space) :
    coverRead d l f y * Z l j = coverRead d j f y * Z l j := by
  unfold coverRead
  rw [← tsum_mul_right,← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [mul_right_comm,sign_block h,mul_right_comm]

theorem covered_slot (r : Regulator) (l : Paper.Field) (f : Space → ℂ)
    (U : GaugeField (r.size*2)) :
    smear (N := r.size) r.mesh r.Z l (coverRead (lengthOf r) l f) U =
      ∑ x : Lattice r.size, ∑ j, ((r.mesh:ℂ)^4 *
        coverRead (lengthOf r) j f (position r.mesh x) * r.Z l j) • latticeField x U j := by
  unfold smear marked
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul,mul_assoc,through_block r.blocks,← mul_assoc]

end
end TargetReconstruction.UniformOrder
