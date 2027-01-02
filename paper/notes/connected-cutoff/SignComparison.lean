import StripPower
import MassSlope

/-! # Comparison to a positive number with the original vacuum denominator

The heat numerator is nonnegative. Dividing it by the massless vacuum
keeps this sign and avoids an estimate of the perturbed denominator.
The auxiliary mass is real and appears only in a single derivative test.
-/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)
    {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) (h0 : 0 < massPartition cut μ 0)
    (O : GaugeField (N*2) → Grassmann N) (ht : Tame O)
    {m B : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hB : 0 ≤ B)
    (hO : ∀ U : GaugeField (N*2), ∀ f : Grassmann N →ₗ[ℂ] ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ w : List (Component N), ‖f (word w)‖ ≤ (Real.sqrt m)⁻¹ ^ w.length * M) →
        ‖f (O U)‖ ≤ B * M)
    (p d : ℕ) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hp : ((p+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
include h h0 ht hm hm1 hB hO hd hp

theorem sign_comparison
    (hn : 0 ≤ heatMoment cut μ O / heatMoment cut μ (fun _ => 1))
    (hs : 2*m*_root_.deriv (massPartition cut μ) m ≤ massPartition cut μ m) :
    ∃ z : ℂ, 0 ≤ z ∧
      ‖z - baseMoment cut μ O / baseMoment cut μ (fun _ => 1)‖ ≤
        2 * B * heatError N p := by
  have hv := heatMoment_vacuum_pos cut h h0
  have hz : 0 ≤ heatMoment cut μ O := by
    have e := mul_nonneg hn hv.le
    rwa [div_mul_cancel₀ _ hv.ne'] at e
  have hb : 0 < baseMoment cut μ (fun _ => 1) := by
    rw [base_vacuum cut h,Complex.zero_lt_real]
    exact h0
  refine ⟨_,div_nonneg hz hb.le,?_⟩
  have ha := amplitude_integrable cut h ht
  have hk : Integrable (fun U => heatReading cut U (O U)) μ := heat_integrable cut h ht
  have hg := (gluino_mass_integrable cut h m).norm
  have hy : ‖heatMoment cut μ O - baseMoment cut μ O‖ ≤
      B * (heatError N p * massPartition cut μ m) := by
    rw [heatMoment,baseMoment,← integral_sub hk ha,massPartition,
      ← integral_const_mul,← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hk.sub ha).norm ((hg.const_mul _).const_mul _) ?_)
    filter_upwards [h] with U hu
    exact mark_heat_bound cut O hm hm1 hB hO p d hd hp U hu
  rw [← sub_div,norm_div,base_vacuum _ h,Complex.norm_real,Real.norm_of_nonneg h0.le]
  have hg' := mass_ratio_of_slope cut h h0 hm hs
  have he : 0 ≤ heatError N p := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  refine (div_le_div_of_nonneg_right hy h0.le).trans ?_
  rw [mul_div_assoc,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg' he) hB).trans_eq (by ring)

end
end Paper.Reflection
