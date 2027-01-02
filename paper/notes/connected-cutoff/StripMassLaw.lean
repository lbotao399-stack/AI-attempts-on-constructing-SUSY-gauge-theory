import StripMassRecovery
import WordComparison

/-! # Heat replacement with the original-law mass ratio

The finite auxiliary law ν need not have a small mass slope or even
a nonzero massless partition. Only μ must have a nonzero massless vacuum.
-/
namespace Paper.Reflection
open MeasureTheory Occupied
open scoped ComplexOrder
noncomputable section

variable {N : ℕ+} (cut : Lattice N)
    {μ ν : Measure (GaugeField (N*2))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (h0 : 0 < massPartition cut μ 0)
    (hv : ∀ᵐ U ∂ν, Regular (fermionLinks U))
    (O : GaugeField (N*2) → Grassmann N) (ht : Tame O)
    {m B : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hB : 0 ≤ B)
    (hO : ∀ U : GaugeField (N*2), ∀ f : Grassmann N →ₗ[ℂ] ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ w : List (Component N), ‖f (word w)‖ ≤ (Real.sqrt m)⁻¹ ^ w.length * M) →
        ‖f (O U)‖ ≤ B * M)
    (p d : ℕ) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hp : ((p+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))

include h h0 hm hm1 in
theorem original_mass_pos : 0 < massPartition cut μ m := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _) (Ne.symm ?_)
  intro hz
  have ht' := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    (gluino_mass_integrable cut h m).norm).mp hz
  apply h0.ne'
  unfold massPartition
  refine (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    (gluino_mass_integrable cut h 0).norm).mpr ?_
  filter_upwards [h,ht'] with U hu he
  exact ((gluino_pos cut _ hu hm hm1).ne' (norm_eq_zero.mp he)).elim

include hv ht hm hm1 hO in
theorem strip_mark_base_bound :
    ‖baseMoment cut ν O‖ ≤ B * massPartition cut ν m := by
  rw [baseMoment,massPartition,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (amplitude_integrable cut hv ht).norm
      ((gluino_mass_integrable cut hv m).norm.const_mul _) ?_)
  filter_upwards [hv] with U hu
  exact mark_base_bound cut O hm hm1 hO U hu

include hv ht hm hm1 hB hO hd hp

theorem strip_mark_heat_bound :
    ‖heatMoment cut ν O - baseMoment cut ν O‖ ≤ B * heatError N p * massPartition cut ν m := by
  have ha := amplitude_integrable cut hv ht
  have hk : Integrable (fun U => heatReading cut U (O U)) ν := heat_integrable cut hv ht
  have hg := (gluino_mass_integrable cut hv m).norm
  rw [heatMoment,baseMoment,← integral_sub hk ha,massPartition,
    mul_assoc,← integral_const_mul,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hk.sub ha).norm ((hg.const_mul _).const_mul _) ?_)
  filter_upwards [hv] with U hu
  exact mark_heat_bound cut O hm hm1 hB hO p d hd hp U hu

theorem strip_mass_sign (hn : 0 ≤ heatMoment cut ν O) :
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - baseMoment cut ν O / (massPartition cut ν m : ℂ)‖ ≤
      B * heatError N p := by
  have he : 0 ≤ heatError N p := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  exact strip_diagonal_sign (mul_nonneg hB he) (integral_nonneg fun _ => norm_nonneg _)
    hn (strip_mark_heat_bound cut hv O ht hm hm1 hB hO p d hd hp)

include h h0 in
theorem strip_mass_original (hv0 : 0 < massPartition cut ν m)
    (hn : 0 ≤ heatMoment cut ν O) {s : ℂ} (hs : 0 ≤ s) :
    ∃ z : ℂ, 0 ≤ z ∧
      ‖z - baseMoment cut μ O / (massPartition cut μ 0 : ℂ)‖ ≤
        (massPartition cut μ m / massPartition cut μ 0) *
          (B * heatError N p + ‖baseMoment cut ν O / (massPartition cut ν m : ℂ) + s -
            baseMoment cut μ O / (massPartition cut μ m : ℂ)‖) :=
  strip_mass_normalization (original_mass_pos cut h h0 hm hm1) hv0 h0 hn
    (strip_mark_heat_bound cut hv O ht hm hm1 hB hO p d hd hp) hs

end
end Paper.Reflection
