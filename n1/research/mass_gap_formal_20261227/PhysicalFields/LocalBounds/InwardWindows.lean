import LocalBounds.TimeMargin

/-!
# Dyadic tails of the original windows near collision

Restricting separation to r ≥ 2⁻ⁿ permits smaller outer and inner windows.
The new inner sequence is exactly the n-shift of the original one, including
its normalization. This avoids a comparison of two unspecified point limits.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000



def Compose.rayFloor (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹

theorem Compose.rayFloor_pos (n : ℕ) : 0 < rayFloor n := by
  unfold rayFloor
  positivity

theorem Compose.rayFloor_small {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, rayFloor n ≤ r := by
  have h : Tendsto rayFloor atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  exact (h.eventually (ge_mem_nhds hr)).exists

def Compose.smallTime (b : ContDiffBump (0:ℝ)) (n : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨b.rIn / 2^n,b.rOut / 2^n,div_pos b.rIn_pos (by positivity),
    (div_lt_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^n)).mpr b.rIn_lt_rOut⟩

theorem Compose.small_value (b : ContDiffBump (0:ℝ)) (n : ℕ) (t : ℝ) :
    smallTime b n t = b (2^n*t) := by
  rw [ContDiffBump.apply,ContDiffBump.apply b]
  simp only [smallTime,sub_zero,smul_eq_mul,div_div_div_cancel_right₀ (by positivity : (2:ℝ)^n ≠ 0)]
  congr 1
  rw [inv_div,div_eq_mul_inv]
  ring

theorem Compose.small_normed (b : ContDiffBump (0:ℝ)) (n : ℕ) (t : ℝ) :
    (smallTime b n).normed volume t = 2^n * b.normed volume (2^n*t) := by
  simp only [ContDiffBump.normed,small_value]
  rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity),smul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem Compose.small_shift (n j : ℕ) :
    timeDilate (timeBump (smallTime innerTime n)) (2^j) = siteTest (n+j) := by
  ext t
  rw [siteTest,timeDilate_apply _ (by positivity),timeDilate_apply _ (by positivity)]
  change (2:ℝ)^j • ((smallTime innerTime n).normed volume (2^j*t) : ℂ) =
    (2:ℝ)^(n+j) • (innerTime.normed volume (2^(n+j)*t) : ℂ)
  rw [small_normed,pow_add,mul_assoc,Complex.real_smul,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_mul]
  ring

#print axioms XuGap.Compose.rayFloor_pos
#print axioms XuGap.Compose.rayFloor_small
#print axioms XuGap.Compose.small_value
#print axioms XuGap.Compose.small_normed
#print axioms XuGap.Compose.small_shift
end XuGap
