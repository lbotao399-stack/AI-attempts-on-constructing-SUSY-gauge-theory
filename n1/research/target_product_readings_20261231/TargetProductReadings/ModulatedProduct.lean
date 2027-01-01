import TargetProductReadings.ShiftGauge
import TargetProductReadings.Direction
import TargetProductReadings.Boxes

/-! Write a joint modulated product as a tensor of individually modulated supported tests. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ}

variable {D : Box k} {b : Factors k}

theorem InBox.compact (hb : InBox b D) (h : Separated D) (i : Fin k) :
    HasCompactSupport (b i) :=
  (h.compact i).of_isClosed_subset (isClosed_tsupport _) (hb i)

def modulated (h : Separated D) (hb : InBox b D) (ξ : Frequency k) : Factors k :=
  fun i => shifted (blockMap i) (b i) (hb.compact h i) ξ

theorem modulated_box (h : Separated D) (hb : InBox b D) (ξ : Frequency k) :
    InBox (modulated h hb ξ) D :=
  fun i => (shifted_support (blockMap i) (b i) (hb.compact h i) ξ).trans (hb i)

theorem modulated_growth (h : Separated D) (hb : InBox b D) (i : Fin k) (s : Orders) :
    Grows (fun ξ => gauge s (modulated h hb ξ i)) :=
  gauge_shift (blockMap i) (b i) (hb.compact h i) s

theorem modulated_eq (h : Separated D) (hb : InBox b D) (ξ : Frequency k) (y : Sites k) :
    Boundary.tensor (modulated h hb ξ) y =
      Boundary.tensor b y * wave ((chart (Sites k)).symm y) ξ := by
  simp only [Boundary.tensor_apply,modulated,shifted_apply,Finset.prod_mul_distrib,wave_product]

end
end TargetReconstruction.UniformOrder
