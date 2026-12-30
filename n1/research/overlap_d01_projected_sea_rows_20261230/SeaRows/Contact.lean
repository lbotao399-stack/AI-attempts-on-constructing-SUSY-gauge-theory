import SeaRows.Reading

/-! The marked unit entry is attached once. Only the centered part receives the factor 1-m. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

def marked (U : Config n) (m : ℝ) (unit : Bool) (f g : Row n) (c : ℝ) : ℂ :=
  ((1-m:ℝ):ℂ) * piece U (center U m) f g c +
    if unit then piece U 1 f g c else 0

include h in
theorem marked_raw (f g : Row n) (c : ℝ) :
    marked U m true f g c = piece U (raw U m) f g c := by
  have e (A B : Op n) : line (A+B) f g = line A f g + line B f g := by
    simp only [line_inner,act,map_add,LinearMap.add_apply,inner_add_right]
  simp only [marked,if_true,piece]
  rw [contact h,mul_add,mul_smul_comm,e,line_scale,add_comm]

include h in
theorem marked_left (f g : Row n) (c : ℝ) :
    vacuum U m * marked U m true f g c =
      leftSourceCoefficient U m 2 ![f ᵥ* heightProjection U c,g] := by
  rw [marked_raw h,projected_raw h]

include h in
theorem unmarked_left (f g : Row n) (c : ℝ) :
    vacuum U m * marked U m false f g c =
      ((1-m:ℝ):ℂ) * leftSourceCoefficient U m 2 (fields U (f ᵥ* heightProjection U c) g) := by
  rw [fields,reduced,projected_center h]
  simp only [marked,Bool.false_eq_true,if_false,add_zero]
  ring

include h in
theorem marked_norm (f g : Row n) (c : ℝ) :
    ‖marked U m false f g c‖ = (1-m) * ‖piece U (center U m) f g c‖ := by
  simp only [marked,Bool.false_eq_true,if_false,add_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h.2.2)]

theorem unit_difference (U : Config n) (m : ℝ) (f g : Row n) :
    ∑ c ∈ spectrumRows U, ‖marked U m true f g c - marked U m false f g c‖ ≤
      ‖col f‖ * ‖col g‖ := by
  simpa [marked,variation] using
    unit_price U f g

include h in
theorem marked_flip (unit : Bool) (f g : Row n) (c : ℝ) :
    marked U m unit f g c = -marked U m unit g f c := by
  cases unit
  · simp only [marked,Bool.false_eq_true,if_false,add_zero]
    rw [flip_piece h (energy_center h) (center_charge h) f g,mul_neg]
  · rw [marked_raw h,marked_raw h,flip_piece h (energy_raw h) (raw_charge h) f g]

#print axioms XuGap.SeaRows.marked
#print axioms XuGap.SeaRows.marked_raw
#print axioms XuGap.SeaRows.marked_left
#print axioms XuGap.SeaRows.unmarked_left
#print axioms XuGap.SeaRows.marked_norm
#print axioms XuGap.SeaRows.unit_difference
#print axioms XuGap.SeaRows.marked_flip

end XuGap.SeaRows
