import LocalRows.Matrix

/-! A scalar extension away from the protected mean. The interpolation leaves the normalization unchanged once the squared radius exceeds the chosen positive cutoff. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

open PatchGap (squared normRadius normalize)

def blend (d r : ℝ) := Real.smoothTransition (2*r/d-1)

def protect (d r : ℝ) := (1-blend d r) + blend d r * r

theorem protect_pos {d : ℝ} (h : 0 < d) (r : ℝ) : 0 < protect d r := by
  by_cases u : 2*r ≤ d
  · have e : blend d r = 0 := Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_one h).mpr u))
    simp [protect,e]
  have v : 0 < r := by linarith
  have k : 0 ≤ blend d r := Real.smoothTransition.nonneg _
  rcases k.eq_or_lt with a|a
  · simp [protect,← a]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (mul_pos a v)

theorem protect_eq {d r : ℝ} (h : 0 < d) (k : d ≤ r) : protect d r = r := by
  have e : blend d r = 1 := Real.smoothTransition.one_of_one_le
    (by rw [le_sub_iff_add_le,le_div_iff₀ h]; linarith)
  simp [protect,e]

theorem smooth_protect (d : ℝ) : ContDiff ℝ ∞ (protect d) := by
  have b : ContDiff ℝ ∞ (blend d) := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const d).sub contDiff_const)
  exact (contDiff_const.sub b).add (b.mul contDiff_id)

def regular (d : ℝ) (M : Mat2) := (Real.sqrt (protect d (squared M)))⁻¹ • M

theorem smooth_regular {d : ℝ} (h : 0 < d) : ContDiff ℝ ∞ (regular d) := by
  have p := (smooth_protect d).comp (PatchGap.smooth_squared.of_le le_top)
  exact ((p.sqrt (fun _ => (protect_pos h _).ne')).inv
    (fun _ => (Real.sqrt_pos.mpr (protect_pos h _)).ne')).smul contDiff_id

theorem regular_eq {d : ℝ} {M : Mat2} (h : 0 < d) (k : d ≤ squared M) :
    regular d M = normalize M := by
  rw [regular,protect_eq h k]
  rfl

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.blend
#print axioms XuGap.LocalRows.protect
#print axioms XuGap.LocalRows.protect_pos
#print axioms XuGap.LocalRows.protect_eq
#print axioms XuGap.LocalRows.smooth_protect
#print axioms XuGap.LocalRows.regular
#print axioms XuGap.LocalRows.smooth_regular
#print axioms XuGap.LocalRows.regular_eq
