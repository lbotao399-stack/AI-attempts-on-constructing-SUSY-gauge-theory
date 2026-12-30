import SeaRows.Square
import SeaRows.Cells
import SeaRows.Commute

/-! Exact massive squared heights and their two line weights. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

def cost (m c : ℝ) : ℝ := m^2 + (1-m^2)*c^2
def radius (m c : ℝ) : ℝ := Real.sqrt (cost m c)

theorem cost_lower (hm : 0 < m) (hm' : m ≤ 1) (c : ℝ) :
    m^2 ≤ cost m c := by
  unfold cost
  exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem radius_lower (hm : 0 < m) (hm' : m ≤ 1) (c : ℝ) : m ≤ radius m c :=
  (Real.sqrt_sq hm.le).symm.trans_le (Real.sqrt_le_sqrt (cost_lower hm hm' c))

theorem radius_sq (hm : 0 < m) (hm' : m ≤ 1) (c : ℝ) : radius m c ^ 2 = cost m c :=
  Real.sq_sqrt ((sq_nonneg _).trans (cost_lower hm hm' c))

theorem radius_strict (hm : 0 < m) (hm' : m < 1) {c d : ℝ}
    (hc : 0 ≤ c) (hcd : c < d) : radius m c < radius m d := by
  apply Real.sqrt_lt_sqrt ((sq_nonneg _).trans (cost_lower hm hm'.le c))
  unfold cost
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (by nlinarith : c^2 < d^2)
    (by nlinarith : 0 < 1 - m^2))

include h in
theorem mass_height (c : ℝ) :
    star (massive U m) * massive U m * heightProjection U c =
      (cost m c : ℂ) • heightProjection U c := by
  rw [mass_square h,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,height_energy,smul_smul,
    ← add_smul,cost,Complex.ofReal_add,Complex.ofReal_mul]

include h in
theorem raw_height (c : ℝ) :
    (cost m c : ℂ) • (raw U m * star (raw U m) * heightProjection U c) =
      heightProjection U c := by
  rw [← mul_smul_comm,← mass_height h,← mul_assoc]
  have id : raw U m * star (raw U m) * (star (massive U m) * massive U m) = 1 := by
    calc
      _ = raw U m * (star (raw U m) * star (massive U m)) * massive U m := by noncomm_ring
      _ = 1 := by rw [← star_mul,right_inverse h,star_one,mul_one,left_inverse h]
  rw [id,one_mul]

include h in
theorem center_height (c : ℝ) :
    (cost m c : ℂ) • (center U m * star (center U m) * heightProjection U c) =
      ((1 - c^2:ℝ):ℂ) • heightProjection U c := by
  have q := (energy_adj (energy_raw h)).eq
  have t : (1 - inverseEnergy U) * star (raw U m) =
      star (raw U m) * (1 - inverseEnergy U) := by
    rw [sub_mul,one_mul,q,mul_sub,mul_one]
  rw [center_square h,mul_assoc (raw U m),t,← mul_assoc (raw U m),mul_assoc,
    sub_mul,one_mul,height_energy,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,
    mul_sub,mul_smul_comm,smul_sub,smul_comm,raw_height h]

#print axioms XuGap.SeaRows.cost
#print axioms XuGap.SeaRows.radius
#print axioms XuGap.SeaRows.cost_lower
#print axioms XuGap.SeaRows.radius_lower
#print axioms XuGap.SeaRows.radius_sq
#print axioms XuGap.SeaRows.radius_strict
#print axioms XuGap.SeaRows.mass_height
#print axioms XuGap.SeaRows.raw_height
#print axioms XuGap.SeaRows.center_height

end XuGap.SeaRows
