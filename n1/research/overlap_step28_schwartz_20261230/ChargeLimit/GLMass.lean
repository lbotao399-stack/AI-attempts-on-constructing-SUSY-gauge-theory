import ChargeLimit.GLInverse

/-! A positive identity coefficient and a nonnegative longitudinal correction for the regulated vector operator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

def fraction (r h : ℝ) (u : Space) := h^2 / denom r h u
def partialSum (x : ℝ) := 1 + x + x^2 + x^3
def transverse (r h : ℝ) (u : Space) := lap r u + h^2 * fraction r h u ^ 3
def longitudinal (r h : ℝ) (u : Space) := partialSum (fraction r h u)^2 - 1
def parallelMass (r h : ℝ) (u : Space) :=
  transverse r h u + longitudinal r h u * lap r u

lemma fraction_nn (r h : ℝ) (u : Space) : 0 ≤ fraction r h u :=
  div_nonneg (sq_nonneg _) (add_nonneg (lap_nonnegative r u) (sq_nonneg _))

lemma Safe.transverse_pos (hs : Safe r h u) : 0 < transverse r h u := by
  unfold transverse
  by_cases hh : h = 0
  · have hv := hs.pos
    rw [denom,hh,zero_pow (by decide),add_zero] at hv
    simpa [hh] using hv
  have hf : 0 < fraction r h u := div_pos (sq_pos_of_ne_zero hh) hs.pos
  exact add_pos_of_nonneg_of_pos (lap_nonnegative _ _) (by positivity)

lemma longitudinal_nn (r h : ℝ) (u : Space) : 0 ≤ longitudinal r h u := by
  have hf := fraction_nn r h u
  apply sub_nonneg.mpr
  apply one_le_pow₀
  unfold partialSum
  exact ((le_add_of_nonneg_right hf).trans (le_add_of_nonneg_right
    (sq_nonneg _))).trans (le_add_of_nonneg_right (pow_nonneg hf 3))

lemma Safe.parallel_pos (hs : Safe r h u) : 0 < parallelMass r h u :=
  add_pos_of_pos_of_nonneg hs.transverse_pos
    (mul_nonneg (longitudinal_nn _ _ _) (lap_nonnegative _ _))

lemma fraction_off (r : ℝ) (u : Space) : fraction r 0 u = 0 := by simp [fraction]

lemma masses_off (r : ℝ) (u : Space) :
    transverse r 0 u = lap r u ∧ longitudinal r 0 u = 0 := by
  simp [transverse,longitudinal,fraction_off,partialSum]

end ChargeLimit.VectorLoop
