import RealSlopes.Sign
import SlopeSelection.Transfer

/-! The same two clipped integrals tend to zero in the original order of quantifiers. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

theorem real_negative_vanishes (g : RealData X) : Vanishes (negativeLoss X) := by
  intro ε p
  filter_upwards [real_small_limits g p] with i k
  by_contra hn
  obtain ⟨t,ht,et⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨z,hz,D,P,s⟩ := real_extract g t
  have m := (real_lower_clip g s (ht.comp hz) i).2
  obtain ⟨j,hj⟩ := (m.eventually (gt_mem_nhds (k (ht.comp hz) s))).exists
  exact et (z j) (le_of_lt hj)

theorem real_positive_vanishes (g : RealData X) : Vanishes (positiveLoss X) :=
  real_transfer g (real_negative_vanishes g)

theorem real_core_width (g : RealData X) : X.lo + X.C₁ < X.hi - X.C₁ := by
  linarith [g.space,g.C₁]

theorem real_core_sub (g : RealData X) : coreWindow X ⊆ Icc X.lo X.hi :=
  Icc_subset_Icc (le_add_of_nonneg_right g.C₁.le) (sub_le_self _ g.C₁.le)

theorem real_core_pos (g : RealData X) : volume (coreWindow X) ≠ 0 := by
  rw [coreWindow,Real.volume_Icc]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (real_core_width g))).ne'

end RealSlopes

#print axioms RealSlopes.real_negative_vanishes
#print axioms RealSlopes.real_positive_vanishes
#print axioms RealSlopes.real_core_width
#print axioms RealSlopes.real_core_sub
#print axioms RealSlopes.real_core_pos
