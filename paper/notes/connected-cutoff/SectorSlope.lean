import WilsonSector
import MassLow

/-! # The remaining low-mode test can be confined to index zero -/
set_option maxHeartbeats 750000
namespace Paper.Reflection
open Occupied MeasureTheory
noncomputable section
variable {N : ℕ+} (hN : Even N.val) (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (hn : 393372 ≤ N.val) (d : ℕ) (hp : ((d+18:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
include hN hn hp

theorem strip_zero_sector_power :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    let m := ((N.val:ℝ)^(d+3))⁻¹
    ((N.val:ℝ)^5)⁻¹ * massPartition (opposite N) μ m ≤ zeroSector (opposite N) μ m := by
  intro μ m
  have hx : (14:ℝ) ≤ N.val := by exact_mod_cast (show 14 ≤ N.val by omega)
  have h1 : (1:ℝ) < N.val := by linarith
  have h2 := zero_lt_one.trans h1
  have hm : 0 < m := by unfold m; positivity
  have hm1 : m < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 (by omega : d+3 ≠ 0))
  have hb : (m/2)⁻¹ ≤ (N.val:ℝ)^(d+4) := by
    unfold m
    rw [inv_div,div_inv_eq_mul,pow_succ _ (d+3),mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
  have hz := strip_zero_sector hN β hw hm hm1 (d+4) hb hn
    (by rwa [show d+4+14 = d+18 by omega])
  have hd : 12*(N.val:ℝ)^4+2 ≤ (N.val:ℝ)^5 := by
    rw [pow_succ _ 4]
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (N.val:ℝ)^4),
      one_le_pow₀ h1.le (n:=4)]
  have hr := weightLaw_regular (wilsonFamily N β hw)
  have hi := (stripPath_ae _ 1 _).mpr hr
  have h0 := stripPath_positive _ hr (weightLaw_vacuum _ (opposite N)) 1
  apply (le_div_iff₀ (h0.trans_le (massPartition_ge_zero_mass _ hi hm.le))).mp
  rw [← one_div]
  exact le_trans (one_div_le_one_div_of_le (by positivity) hd) hz

theorem strip_zero_sector_ratio (q : ℕ) (E : Set (GaugeField (N*2))) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    let Z := massPartition (opposite N) μ
    let m := ((N.val:ℝ)^(d+3))⁻¹
    let t := ((N.val:ℝ)^(d+q+9))⁻¹
    (∀ᵐ U ∂μ.restrict E,
      lowCount (opposite N) (fermionLinks U) (N.val^(2*d)) ≤ 1/2) →
    ((N.val:ℝ)^q)⁻¹ * zeroSector (opposite N) μ m ≤
      (∫ U in E, ‖gluinoIntegral (opposite N) (fermionLinks U) m 0‖ ∂μ) →
    Z t / Z 0 ≤ 2 ∧ ∀ z : ℂ, ‖z‖ < t →
      (massVacuum (opposite N) μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0 := by
  intro μ Z m t he hE
  have hn' : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  have hv : ((N.val:ℝ)^(q+5))⁻¹ * Z m ≤
      (∫ U in E, ‖gluinoIntegral (opposite N) (fermionLinks U) m 0‖ ∂μ) := by
    rw [pow_add,mul_inv, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (strip_zero_sector_power hN β hw hn d hp) (by positivity)).trans hE
  have ht : 0 < t := by unfold t; positivity
  have hs := strip_slope_of_event β hw d (q+5) (by omega : 8 ≤ N.val) E he hv
  rw [show d+(q+5)+4 = d+q+9 by omega] at hs
  have hr := weightLaw_regular (wilsonFamily N β hw)
  have hi := (stripPath_ae _ 1 _).mpr hr
  have h0 := stripPath_positive _ hr (weightLaw_vacuum _ (opposite N)) 1
  exact ⟨mass_ratio_of_slope _ hi h0 ht hs,mass_disk_of_slope _ hi h0 ht hs⟩

end
end Paper.Reflection
