import NeutralTail

/-! # A mass ratio and a real-part bound from a conditional neutral event -/
set_option maxHeartbeats 800000
namespace Paper.Reflection
open Occupied MeasureTheory
noncomputable section
variable {N : ℕ+}

theorem strip_neutral_ratio (hN : Even N.val) (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (hn : 393372 ≤ N.val) {m s : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (b : ℕ) (hb : (s*m/2)⁻¹ ≤ (N.val:ℝ)^b)
    (hp : ((b+14:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    (k : ℕ) (hk : 24 * (N.val:ℝ)^4 * k * m^2 ≤ 1) (E : Set (GaugeField (N*2))) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    let Z := massPartition (opposite N) μ
    let t := s*m/16
    (∀ᵐ U ∂μ.restrict E, lowCount (opposite N) (fermionLinks U) k ≤ 1/2) →
    8*s^2 * zeroSector (opposite N) μ m ≤
      (∫ U in E, ‖gluinoIntegral (opposite N) (fermionLinks U) m 0‖ ∂μ) →
    Z t / Z 0 ≤ 19/10 ∧ ∀ z : ℂ, ‖z‖ ≤ t →
      Z 0 / 10 ≤ ((massVacuum (opposite N) μ).eval₂ (algebraMap ℝ ℂ) z).re := by
  intro μ Z t he hE
  let cut := opposite N
  have hr := weightLaw_regular (wilsonFamily N β hw)
  have hi : ∀ᵐ U ∂μ, Regular (fermionLinks U) := (stripPath_ae _ 1 _).mpr hr
  have h0 : 0 < Z 0 := stripPath_positive _ hr (weightLaw_vacuum _ cut) 1
  have hu : zeroSector cut μ (s*m) ≤ Z 0 + s^2 * zeroSector cut μ m :=
    zeroSector_quadratic cut hi hm.le hs.le hs1
  have hj : s^2 * zeroSector cut μ m ≤ Z 0 / 2 := by
    have hz' : 0 < massPartition cut μ m :=
      (show 0 < massPartition cut μ 0 from h0).trans_le (massPartition_ge_zero_mass cut hi hm.le)
    let α := 8*s^2 * zeroSector cut μ m / massPartition cut μ m
    have hh : α * massPartition cut μ m = 8*s^2 * zeroSector cut μ m :=
      div_mul_cancel₀ _ hz'.ne'
    have ht := (lowCount_on_event cut hi (m:=m) (α:=α) he (hh.trans_le hE)).trans
      (lowCount_integral_bound cut hi hk)
    change _ ≤ 2*Z 0 at ht
    linarith only [hh,ht]
  have hsm : s*m < 1 := (mul_le_of_le_one_left hm.le hs1).trans_lt hm1
  have hf := strip_sector_scale hN β hw (mul_pos hs hm) hsm b hb hn hp (s:=1/16)
    (by norm_num) (by norm_num)
  have ht : 0 < t := by unfold t; positivity
  have hZ : Z t ≤ 19/10 * Z 0 := by
    have ha : Z t ≤ 19/15 * zeroSector cut μ (s*m) := by
      rw [show t = 1/16*(s*m) by unfold t;ring,
        show (19:ℝ)/15 = 1+4*(1/16/(1-1/16)) by norm_num]
      exact hf
    linarith only [ha,hu,hj]
  refine ⟨(div_le_iff₀ h0).mpr hZ,?_⟩
  intro z hz
  have hv : (massVacuum cut μ).eval t ≤ 19/10 * (massVacuum cut μ).eval 0 := by
    rw [massVacuum_eval cut hi ht.le,massVacuum_eval cut hi le_rfl]
    exact hZ
  have hl := mass_real_part_lower _ (massVacuum_nonneg cut hi) hv z hz
  rw [massVacuum_eval cut hi le_rfl] at hl
  change (t-(19/10-1)*‖z‖)*Z 0 ≤ t*((massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z).re at hl
  apply (mul_le_mul_iff_right₀ ht).mp
  change _ ≤ t*((massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z).re
  linarith only [hl,mul_le_mul_of_nonneg_right hz h0.le]

end
end Paper.Reflection
