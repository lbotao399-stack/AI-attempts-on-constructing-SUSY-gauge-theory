import Paper.Step24

/-! An explicit smooth trace cutoff with an inner plateau and prescribed small support. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped ContDiff Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

def wall (r t : ℝ) := Real.smoothTransition (2*(1-(2-t)^2/r^4))

def collar (r : ℝ) (g : SU2) := wall r (Matrix.trace g.val).re

theorem smooth (r : ℝ) : ContDiff ℝ ∞ (wall r) := by
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.mul (contDiff_const.sub
      (((contDiff_const.sub contDiff_id).pow 2).div_const (r^4))))

theorem trace_four (g : SU2) : ‖g.val - 1‖^4 = (2 - (Matrix.trace g.val).re)^2 := by
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, size_trace, sq_abs]

theorem collar_eq (r : ℝ) (g : SU2) :
    collar r g = Real.smoothTransition (2*(1-‖g.val - 1‖^4/r^4)) := by
  rw [trace_four]
  rfl

theorem inner {r : ℝ} (hr : 0 < r) (g : SU2) (h : ‖g.val - 1‖ ≤ r / 2) :
    collar r g = 1 := by
  rw [collar_eq]
  apply Real.smoothTransition.one_of_one_le
  have b : ‖g.val - 1‖^4/r^4 ≤ 1/16 := by
    rw [div_le_iff₀ (by positivity : 0 < r^4)]
    calc
      _ ≤ (r / 2)^4 := pow_le_pow_left₀ (norm_nonneg _) h _
      _ = _ := by ring
  linarith

theorem outer {r : ℝ} (hr : 0 < r) (g : SU2) (h : collar r g ≠ 0) :
    ‖g.val - 1‖ < r := by
  by_contra! w
  apply h
  rw [collar_eq]
  apply Real.smoothTransition.zero_of_nonpos
  have b : 1 ≤ ‖g.val - 1‖^4/r^4 :=
    (one_le_div (by positivity : 0 < r^4)).mpr (pow_le_pow_left₀ hr.le w _)
  linarith

theorem suitable {r : ℝ} (hr : 0 < r) (h : r ≤ 1/1000) : IsCutoff (collar r) := by
  refine ⟨⟨wall r,smooth r,fun _ => rfl⟩,fun _ => Real.smoothTransition.nonneg _,?_,
    fun g hg => (outer hr g hg).le.trans h⟩
  rw [inner hr 1]
  · exact one_pos
  · simpa using (half_pos hr).le

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.wall
#print axioms TargetCenteredSusceptibility.collar
#print axioms TargetCenteredSusceptibility.smooth
#print axioms TargetCenteredSusceptibility.trace_four
#print axioms TargetCenteredSusceptibility.collar_eq
#print axioms TargetCenteredSusceptibility.inner
#print axioms TargetCenteredSusceptibility.outer
#print axioms TargetCenteredSusceptibility.suitable
