import TwistHeat
import SignCriterion

/-! # From a positive thermal reading to a quantitative zero-index probability -/
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff Reflection
noncomputable section
variable {N : ℕ+}

theorem angular_error_small (hn : 393372 ≤ N.val) :
    2*((6*N.val^4:ℕ):ℝ)*heatError N 5 ≤ 1 := by
  have hx : (393372:ℝ) ≤ N.val := by exact_mod_cast hn
  have hp : 0 < (N.val:ℝ) := by linarith only [hx]
  have ht := sign_heat_error (N:=N) 5 (A:=6) (by norm_num) hn
  have hb : 786744 * 6 / (N.val:ℝ) ≤ N.val := by
    rw [div_le_iff₀ hp]
    nlinarith only [hx]
  push_cast
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [one_mul]
  exact le_trans (le_of_eq (by ring)) (ht.trans hb)

variable (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (b : ℕ) (hb : (m/2)⁻¹ ≤ (N.val:ℝ)^b)
include h hm1 hb hm

theorem angular_heat_error (p : ℕ)
    (hp : ((p+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ)) (θ : ℝ) :
    let z := polarMass m θ
    ‖(‖1-z‖:ℂ)^(6*N.val^4) * heatMoment cut μ (fun _ => twistedInsertion N z) -
        ∫ U, axialMass cut (fermionLinks U) m θ ∂μ‖ ≤
      heatError N p * massPartition cut μ m := by
  intro z
  have ht : Integrable (fun U => heatReading cut U (twistedInsertion N z)) μ :=
    heat_integrable cut h (tame_const _)
  have hi := ht.const_mul ((‖1-z‖:ℂ)^(6*N.val^4))
  have ha := axialMass_integrable cut h m θ
  rw [heatMoment,← integral_const_mul,← integral_sub hi ha,massPartition,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (hi.sub ha).norm ((gluino_mass_integrable cut h m).norm.const_mul _)
  filter_upwards [h] with U hu
  exact twisted_heat_bound cut U hu p b hm hm1 hb hp θ

theorem angular_heat_lower (p : ℕ)
    (hp : ((p+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ)) (θ : ℝ)
    (ht : 0 ≤ (heatMoment cut μ (fun _ => twistedInsertion N (polarMass m θ))).re) :
    -(heatError N p * massPartition cut μ m) ≤ angularReading cut μ m θ := by
  have he := angular_heat_error cut h hm hm1 b hb p hp θ
  have hh := (Complex.re_le_norm _).trans he
  have hj : angularReading cut μ m θ = (∫ U, axialMass cut (fermionLinks U) m θ ∂μ).re :=
    integral_re (axialMass_integrable cut h m θ)
  rw [Complex.sub_re,← Complex.ofReal_pow,Complex.re_ofReal_mul,← hj] at hh
  linarith only [hh,mul_nonneg (pow_nonneg (norm_nonneg (1-polarMass m θ)) (6*N.val^4)) ht]

theorem angular_heat_probability (hn : 393372 ≤ N.val)
    (hp : ((5+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    (hz : 0 < massPartition cut μ m)
    (ht : ∀ θ : ℝ, 0 ≤ (heatMoment cut μ (fun _ => twistedInsertion N (polarMass m θ))).re) :
    1/(2*(((6*N.val^4:ℕ):ℝ)+1)) ≤ zeroSector cut μ m / massPartition cut μ m := by
  refine zeroSector_probability cut h hm.le hz le_rfl (angular_error_small hn) ?_
  exact fun _ _ => angular_heat_lower cut h hm hm1 b hb 5 hp _ (ht _)

end
end Paper.Occupied
