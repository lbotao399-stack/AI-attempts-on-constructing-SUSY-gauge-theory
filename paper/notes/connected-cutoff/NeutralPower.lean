import NeutralRatio

/-! # Conditional neutral probability with half the exponent in the comparison radius -/
namespace Paper.Reflection
open Occupied MeasureTheory
noncomputable section
variable {N : ℕ+}

theorem strip_neutral_power (hN : Even N.val) (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (hn : 393372 ≤ N.val) (d q : ℕ)
    (hp : ((d+(q+1)/2+18:ℕ):ℝ) ≤ Real.log (N.val:ℝ)) (E : Set (GaugeField (N*2))) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    let Z := massPartition (opposite N) μ
    let m := ((N.val:ℝ)^(d+3))⁻¹
    let t := m / (64*(N.val:ℝ)^((q+1)/2))
    (∀ᵐ U ∂μ.restrict E, lowCount (opposite N) (fermionLinks U) (N.val^(2*d)) ≤ 1/2) →
    ((N.val:ℝ)^q)⁻¹ * zeroSector (opposite N) μ m ≤
      (∫ U in E, ‖gluinoIntegral (opposite N) (fermionLinks U) m 0‖ ∂μ) →
    Z t / Z 0 ≤ 19/10 ∧ ∀ z : ℂ, ‖z‖ ≤ t →
      Z 0/10 ≤ ((massVacuum (opposite N) μ).eval₂ (algebraMap ℝ ℂ) z).re := by
  intro μ Z m t he hE
  let r := (q+1)/2
  let s := (4*(N.val:ℝ)^r)⁻¹
  have hx : (8:ℝ) ≤ N.val := by exact_mod_cast (show 8 ≤ N.val by omega)
  have h1 : (1:ℝ) < N.val := by linarith only [hx]
  have hn' := zero_lt_one.trans h1
  have hm : 0 < m := by unfold m; positivity
  have hm1 : m < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 (by omega : d+3 ≠ 0))
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [one_le_pow₀ h1.le (n:=r)])
  have hb : (s*m/2)⁻¹ ≤ (N.val:ℝ)^(d+r+4) := by
    unfold s m
    rw [inv_div,← mul_inv,div_inv_eq_mul,
      show d+r+4 = (d+3)+r+1 by omega,pow_succ _ (d+3+r),pow_add _ (d+3) r]
    linarith only [mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ (N.val:ℝ)^(d+3)*(N.val:ℝ)^r)]
  have hk : 24 * (N.val:ℝ)^4 * ↑(N.val^(2*d)) * m^2 ≤ 1 := by
    unfold m
    rw [Nat.cast_pow,mul_comm 2 d,pow_mul,pow_add _ d 3]
    field_simp
    nlinarith only [hx]
  have ha : 8*s^2 ≤ ((N.val:ℝ)^q)⁻¹ := by
    have ht : (N.val:ℝ)^q ≤ ((N.val:ℝ)^r) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ h1.le (by unfold r; omega)
    unfold s
    field_simp
    linarith only [ht, sq_nonneg ((N.val:ℝ)^r)]
  have hv : 0 ≤ zeroSector (opposite N) μ m :=
    integral_nonneg fun _ => ite_nonneg (norm_nonneg _) le_rfl
  rw [show t = s*m/16 by unfold t s r; ring]
  exact strip_neutral_ratio hN β hw hn hm hm1 hs hs1 (d+r+4) hb
    (by rwa [show d+r+4+14 = d+r+18 by omega]) (N.val^(2*d)) hk E he
    ((mul_le_mul_of_nonneg_right ha hv).trans hE)

end
end Paper.Reflection
