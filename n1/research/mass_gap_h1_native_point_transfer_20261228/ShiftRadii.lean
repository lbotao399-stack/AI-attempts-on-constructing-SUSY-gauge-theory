import D4Bridge.TransferUnits
import XuGap.ConeBand

/-! In a band enlarged by a power of four, moving along the same
annulus amounts to dropping a finite prefix of the relative radii. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000


theorem radii_shift (e : ℝ) (p k : ℕ) :
    ((1/2:ℝ)^k)^2 * e = shrinkingTransfer (e * ((4^p:ℕ):ℝ)) (p+k) := by
  have h : ((1/2:ℝ)^k)^2 = (1/4:ℝ)^k := by
    rw [← pow_mul,mul_comm k 2,pow_mul]
    norm_num
  rw [h,shrinkingTransfer,pow_add]
  push_cast
  have u : (4:ℝ)^p * (1/4:ℝ)^p = 1 := by rw [← mul_pow]; norm_num
  linear_combination -((1/4:ℝ)^k * e)*u

theorem radii_bound (p k : ℕ) :
    (shrinkingTransfer 1 (p+k))^((3:ℝ)/2) ≤ (1/2:ℝ)^(3*k) := by
  rw [shell_power_exact]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem low_heights (n : ℕ) (hn : 0 < n) :
    ∀ᶠ i in atTop, 0 < dyadicEnergy i * n ∧ dyadicEnergy i * n ≤ 1 / 8 := by
  have h : Tendsto (fun i => dyadicEnergy i * n) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_mul,Function.comp_id] using (dyadic_zero id strictMono_id).mul_const (n:ℝ)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))] with i hi
  exact ⟨mul_pos (dyadic_pos _) (Nat.cast_pos.mpr hn),le_of_lt hi⟩

theorem local_scaled (d e n : ℝ) (he : 0 < e) (hn : 0 ≤ n)
    (B t r : ℝ) (hB : 0 ≤ B) (ht : t ≤ r)
    (z : ℝ) (hz : z ≤ B * (e*n)^d * t) : z / e^d ≤ B * n^d * r := by
  rw [div_le_iff₀ (by positivity : 0 < e^d)]
  rw [Real.mul_rpow he.le hn] at hz
  apply hz.trans
  calc B * (e ^ d * n ^ d) * t ≤ B * (e ^ d * n ^ d) * r :=
         mul_le_mul_of_nonneg_left ht (by positivity)
       _ = _ := by ring

#print axioms XuGap.NativeSchwartz.radii_shift
#print axioms XuGap.NativeSchwartz.radii_bound
#print axioms XuGap.NativeSchwartz.low_heights
#print axioms XuGap.NativeSchwartz.local_scaled
end XuGap.NativeSchwartz
