import TargetReconstruction.Energy.Slope.Facts
import TargetReconstruction.Energy.Slope.Points

/-!
# The estimates without `growth` give the hypotheses of the selection

`Facts` has `point`, `magnetic`, the upper bound of `rate`, `0 < k` and `2 V i ≤ V (i + k)` in place of `scalar`, `small` and `81 V i ≤ V (i + k)`. The proofs are in `Points.lean`. This is a deduction between two lists; no estimate is proved.
-/

namespace TargetReconstruction.Energy

/-- **Closed: the list of estimates `GoodNoGrowth` gives the hypotheses `Facts` of the selection.** -/
theorem facts_of_goodNoGrowth {X : Model} (h : X.GoodNoGrowth) : Facts X where
  R := h.R
  lo := h.lo
  hi := h.hi
  C₁ := h.C₁
  space := h.space
  kpos := Slope.kpos h
  volume_one := h.one
  volume_step := Slope.volume_step h
  size := h.size
  point := Slope.point h
  real := h.real
  ratio := h.ratio
  twist := h.twist
  magnetic := Slope.magnetic h
  coupling := h.coupling
  rate := Slope.rate h
  same := h.same
  shift := h.shift
  sign := h.sign

end TargetReconstruction.Energy
