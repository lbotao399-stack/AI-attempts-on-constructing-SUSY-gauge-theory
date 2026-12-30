import SeaRows.Rows
import SeaRows.Price

/-! The signed two-source readout and the row norm are evaluated on the very same gauge field. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

def power (U : Config n) (m : ℝ) (f : Row n) : ℝ :=
  (⟪dual f,act (center U m) (dual f)⟫_ℂ).re

def paired (U : Config n) (m s : ℝ) (f : Row n) : ℂ :=
  (s:ℂ) * (vacuum U m * line (center U m) f (spinRow f))

include h in
theorem power_eq (f : Row n) : power U m f = m * ‖act (star (center U m)) (dual f)‖ ^ 2 :=
  real_diagonal h _

include h in
theorem power_nonneg (f : Row n) : 0 ≤ power U m f := by
  rw [power_eq h]
  exact mul_nonneg h.2.1.le (sq_nonneg _)

include h in
theorem signed_pair {f : Row n} {s : ℝ} (w : Weyl (dual f) s) :
    paired U m s f = vacuum U m * (power U m f : ℂ) := by
  rw [paired,line_inner,right_spin,w.2,map_smul,inner_smul_right,weyl_scalar h w,power_eq h]
  have hs : (s:ℂ)^2 = 1 := by exact_mod_cast w.1
  rw [show ∀ p z : ℂ, s * (p * (s * z)) = p * ((s:ℂ)^2 * z) from
    fun p z => by ring,hs,one_mul]

include h in
theorem read_diagonal {f : Row n} {s : ℝ} (w : Weyl (dual f) s) :
    (paired U m s f).re = (vacuum U m).re * (m * ‖act (star (center U m)) (dual f)‖^2) := by
  rw [signed_pair h w,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    power_eq h]

#print axioms XuGap.SeaRows.power
#print axioms XuGap.SeaRows.paired
#print axioms XuGap.SeaRows.power_eq
#print axioms XuGap.SeaRows.power_nonneg
#print axioms XuGap.SeaRows.signed_pair
#print axioms XuGap.SeaRows.read_diagonal

end XuGap.SeaRows
