-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

/-- Covariance from all four cells in a two-sign probability table. -/
theorem sheet_sign_covariance (p q r s : ℝ) (hsum : p+q+r+s=1) :
    (p-q-r+s) - (p+q-r-s)*(p-q+r-s) = 4*(p*s-q*r) := by
  calc
    _ = (p-q-r+s)*(p+q+r+s) - (p+q-r-s)*(p-q+r-s) := by rw [hsum, mul_one]
    _ = _ := by ring

/-- For square roots of the four probabilities, the covariance modulus
is bounded by the affinity for flipping both signs together. -/
theorem sheet_sign_affinity (u v w z : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hsum : u^2+v^2+w^2+z^2=1) :
    |4*(u^2*z^2-v^2*w^2)| ≤ 2*(u*z+v*w) := by
  have h₁ : 0 ≤ 1-2*(u*z-v*w) := by nlinarith [sq_nonneg (u-z), sq_nonneg (v+w)]
  have h₂ : 0 ≤ 1+2*(u*z-v*w) := by nlinarith [sq_nonneg (u+z), sq_nonneg (v-w)]
  have hab : 0 ≤ u*z+v*w := add_nonneg (mul_nonneg hu hz) (mul_nonneg hv hw)
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg h₂ hab], by nlinarith [mul_nonneg h₁ hab]⟩

/-- Any bounded terminal mark on an actual October step costs at most the
absolute fine density on the discarded event, in undivided vacuum units. -/
theorem discarded_sheet_observation {c f : Side} {G : Gauge}
    (S : StepData c f) (β : ℝ) (hk : S.IsKernel β G)
    (F : Config G f → ℝ) (hf : Integrable F (prior G f))
    (A : Set (Config G f)) (hA : MeasurableSet A)
    (L : Config G c → ℝ) (hm : Measurable L) (hL : ∀ V, |L V| ≤ 1) :
    |∫ V, L V * S.push β (A.indicator F) V ∂prior G c|
      ≤ ∫ U in A, |F U| ∂prior G f := by
  let H := A.indicator F
  have hi : Integrable H (prior G f) := hf.indicator hA
  have hdom (V : Config G c) : |S.push β H V| ≤ S.push β (fun U => |H U|) V := by
    unfold StepData.push
    simpa only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg (hk.positive _ _)]
      using norm_integral_le_integral_norm (fun U => S.density β U V • H U) (μ := prior G f)
  have hprod := (S.push_integrable hk _ hi).bdd_mul hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun V => show ‖L V‖ ≤ 1 from hL V))
  calc
    _ ≤ ∫ V, |L V * S.push β H V| ∂prior G c := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun V => L V * S.push β H V) (μ := prior G c)
    _ ≤ ∫ V, S.push β (fun U => |H U|) V ∂prior G c := by
      apply integral_mono hprod.abs (S.push_integrable hk _ hi.abs)
      intro V
      change |L V * S.push β H V| ≤ _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hL V)).trans (hdom V)
    _ = _ := by
      rw [S.push_integral hk _ hi.abs, ← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards with U
      by_cases h : U ∈ A <;> simp [H, Set.indicator, h]


#print axioms sheet_sign_covariance
#print axioms sheet_sign_affinity
#print axioms discarded_sheet_observation
end OctoberRecovery
