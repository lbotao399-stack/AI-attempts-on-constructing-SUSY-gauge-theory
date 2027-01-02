import StripWilson
import SignCriterion

/-! # Site response with a positive auxiliary mass in the denominator

The massless insertion is unchanged. This response uses the massive
vacuum as the centering vector, so it is a distinct site hypothesis.
Only the law at t = 0 enters the mass slope in the criterion below.
-/
namespace Paper.Reflection
open MeasureTheory Occupied
open scoped ComplexOrder
noncomputable section

variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N) (ht : Tame O)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

def stripMassResponse (m : ℝ) (x : Lattice N) (t : ℝ) : ℂ :=
  tiltConnected (weightLaw (wilsonFamily N β hw)) stripEnergy
    (fun U => amplitude (opposite N) (fermionLinks U) (O U))
    (fun U => gluinoIntegral (opposite N) (fermionLinks U) m 0) (stripSite x) t

include hm hm1
private theorem stripMassResponse_vacuum (t : ℝ) :
    tiltedIntegral (weightLaw (wilsonFamily N β hw)) stripEnergy
      (fun U => gluinoIntegral (opposite N) (fermionLinks U) m 0) t ≠ 0 := by
  have h := weightLaw_regular (wilsonFamily N β hw)
  have h0 := weightLaw_vacuum (wilsonFamily N β hw) (opposite N)
  have hr := (stripPath_ae _ t _).mpr h
  rw [← stripPath_integral,← mass_partition_value (opposite N) hr hm.le hm1]
  exact Complex.ofReal_ne_zero.mpr (stripPath_positive _ h
    (original_mass_pos (opposite N) h h0 hm hm1) t).ne'

private theorem stripMassResponse_endpoints :
    let μ := weightLaw (wilsonFamily N β hw)
    let f := fun U => amplitude (opposite N) (fermionLinks U) (O U)
    let v := fun U => gluinoIntegral (opposite N) (fermionLinks U) m 0
    stripMassResidual β hw O m =
      tiltedIntegral μ stripEnergy f 1 / tiltedIntegral μ stripEnergy v 1 -
        (∫ U, f U ∂μ) / (∫ U, v U ∂μ) := by
  intro μ f v
  have h := weightLaw_regular (wilsonFamily N β hw)
  have hr := (stripPath_ae _ 1 _).mpr h
  unfold f v
  rw [← stripPath_integral,← stripPath_integral,
    ← mass_partition_value (opposite N) hr hm.le hm1,
    ← mass_partition_value (opposite N) h hm.le hm1,stripPath_one]
  rfl

include ht

theorem stripMassResponse_integral :
    stripMassResidual β hw O m =
      ∫ t in (0:ℝ)..1, ∑ x ∈ stripSites N, stripMassResponse β hw O m x t := by
  have h := weightLaw_regular (wilsonFamily N β hw)
  rw [stripMassResponse_endpoints β hw O hm hm1]
  exact (tiltConnected_integral stripEnergy_continuous
    (amplitude_integrable (opposite N) h ht) (gluino_mass_integrable (opposite N) h m)
    (stripMassResponse_vacuum β hw hm hm1) (stripSites N) stripSite stripSite_continuous
    (fun _ => rfl)).symm

theorem stripMassResponse_bound {D : ℝ}
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N, ‖stripMassResponse β hw O m x t‖ ≤ D) :
    ‖stripMassResidual β hw O m‖ ≤ (stripSites N).card * D := by
  have h := weightLaw_regular (wilsonFamily N β hw)
  rw [stripMassResponse_endpoints β hw O hm hm1]
  exact tiltConnected_bound stripEnergy_continuous
    (amplitude_integrable (opposite N) h ht) (gluino_mass_integrable (opposite N) h m)
    (stripMassResponse_vacuum β hw hm hm1) (stripSites N) stripSite stripSite_continuous
    (fun _ => rfl) hb

theorem strip_mass_criterion (hN : Even N.val)
    {p d : ℕ} (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hp : ((p+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    {A D : ℝ} (hA : 0 ≤ A) (hn : 393372 ≤ N.val)
    (hO : ∀ U : GaugeField (N*2), ∀ f : Grassmann N →ₗ[ℂ] ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ l : List (Component N), ‖f (word l)‖ ≤ (Real.sqrt m)⁻¹ ^ l.length * M) →
        ‖f (O U)‖ ≤ (A * (N.val:ℝ)^p) * M)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N, ‖stripMassResponse β hw O m x t‖ ≤ D)
    (hpos : 0 ≤ transferMoment (opposite N) β w O) :
    let Z := massPartition (opposite N) (weightLaw (wilsonFamily N β hw))
    2 * m * _root_.deriv Z m ≤ Z m →
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ ≤
      786744 * A / (N.val:ℝ) + 2*((stripSites N).card * D) := by
  intro Z hs
  have h := weightLaw_regular (wilsonFamily N β hw)
  have h0 := weightLaw_vacuum (wilsonFamily N β hw) (opposite N)
  have hv := mass_ratio_of_slope (opposite N) h h0 hm hs
  obtain ⟨z,hz,he⟩ := strip_mass_wilson β hw O hN ht hm hm1
    (show 0 ≤ A * (N.val:ℝ)^p by positivity) hO p d hd hp hpos (le_refl (0:ℂ))
  rw [add_zero] at he
  have hE : 0 ≤ heatError N p := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  refine ⟨z,hz,(he.trans (mul_le_mul_of_nonneg_right hv (by positivity))).trans ?_⟩
  rw [mul_add,← mul_assoc]
  exact add_le_add (sign_heat_error p hA hn)
    (mul_le_mul_of_nonneg_left (stripMassResponse_bound β hw O ht hm hm1 hb) (by norm_num))

end
end Paper.Reflection
