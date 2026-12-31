import SlopeSelection.Sign

/-! Apply compactness on a hypothetical sequence of bad cutoffs at one
fixed period. Only then use the finite-cutoff comparison across periods. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

variable {X : Model}


theorem negative_vanishes (g : Facts X) : Vanishes (negativeLoss X) := by
  intro ε p
  filter_upwards [small_limits g p] with i k
  by_contra hn
  obtain ⟨t,ht,et⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨z,hz,D,P,d,s⟩ := extract g t
  have m := (lower_clip g s (ht.comp hz) i).2
  obtain ⟨j,hj⟩ := (m.eventually (gt_mem_nhds (k (ht.comp hz) s))).exists
  exact et (z j) (le_of_lt hj)

theorem positive_vanishes (g : Facts X) : Vanishes (positiveLoss X) :=
  transfer g (negative_vanishes g)

def coreWindow (X : Model) := Icc (X.lo+X.C₁) (X.hi-X.C₁)

theorem core_width (g : Facts X) : X.lo + X.C₁ < X.hi - X.C₁ := by
  linarith [g.space,g.C₁]

theorem core_sub (g : Facts X) : coreWindow X ⊆ Icc X.lo X.hi :=
  Icc_subset_Icc (le_add_of_nonneg_right g.C₁.le) (sub_le_self _ g.C₁.le)

theorem core_pos (g : Facts X) : volume (coreWindow X) ≠ 0 := by
  rw [coreWindow,Real.volume_Icc]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (core_width g))).ne'

end SlopeSelection

#print axioms SlopeSelection.negative_vanishes
#print axioms SlopeSelection.positive_vanishes
#print axioms SlopeSelection.core_width
#print axioms SlopeSelection.core_sub
#print axioms SlopeSelection.core_pos
