-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

/-- Every coarse field has an absolute fine-source envelope. -/
theorem signed_observation_envelope {c f : Side} {G : Gauge}
    (S : StepData c f) (β : ℝ) (h : S.IsKernel β G) (F : Config G f → ℝ)
    (V : Config G c) : |S.push β F V| ≤ S.push β (fun U => |F U|) V := by
  unfold StepData.push
  simpa only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg (h.positive _ _)]
    using norm_integral_le_integral_norm (fun U => S.density β U V • F U) (μ := prior G f)

/-- Unfolded observations with a small signed vacuum or a large normalized
    marked coefficient have bounded mass under the pushed absolute vacuum. -/
theorem signed_observation_exception {c f : Side} {G : Gauge}
    (S : StepData c f) (β : ℝ) (h : S.IsKernel β G)
    (F P : Config G f → ℝ) (hf : Integrable F (prior G f)) (hp : Integrable P (prior G f))
    (t : ℝ) (ht : 0 < t) (A : Set (Config G c)) (hA : MeasurableSet A)
    (bad : ∀ V ∈ A,
      2 * S.push β F V ≤ S.push β (fun U => |F U|) V ∨
      t * S.push β F V ≤ |S.push β P V|) :
    t * (∫ V in A, S.push β (fun U => |F U|) V ∂prior G c) ≤
      2*t*((∫ U, |F U| ∂prior G f) - ∫ U, F U ∂prior G f) +
      2*(∫ U, |P U| ∂prior G f) := by
  let B := S.push β (fun U => |F U|)
  let Z := S.push β F
  let Q := S.push β (fun U => |P U|)
  have hb : Integrable B (prior G c) := S.push_integrable h _ hf.abs
  have hz : Integrable Z (prior G c) := S.push_integrable h _ hf
  have hq : Integrable Q (prior G c) := S.push_integrable h _ hp.abs
  have nonnegZ (V) : 0 ≤ B V - Z V := by
    exact sub_nonneg.mpr ((le_abs_self _).trans (signed_observation_envelope S β h F V))
  have nonnegQ (V) : 0 ≤ Q V :=
    (abs_nonneg _).trans (signed_observation_envelope S β h P V)
  have hd : Integrable (fun V => B V - Z V) (prior G c) := hb.sub hz
  have hi₁ : Integrable (fun V => 2*t*(B V-Z V)) (prior G c) := hd.const_mul _
  have hi₂ : Integrable (fun V => 2*Q V) (prior G c) := hq.const_mul _
  have hi : Integrable (fun V => 2*t*(B V-Z V)+2*Q V) (prior G c) := hi₁.add hi₂
  calc
    _ = ∫ V in A, t * B V ∂prior G c := (integral_const_mul _ _).symm
    _ ≤ ∫ V in A, 2*t*(B V-Z V)+2*Q V ∂prior G c := by
      apply setIntegral_mono_on (hb.const_mul t).integrableOn hi.integrableOn hA
      intro V hV
      change t * B V ≤ 2*t*(B V-Z V)+2*Q V
      rcases bad V hV with hh | hh
      · change 2 * Z V ≤ B V at hh
        nlinarith [mul_nonneg (le_of_lt ht) (sub_nonneg.mpr hh), nonnegQ V]
      · have hbound : t * Z V ≤ Q V :=
          hh.trans (signed_observation_envelope S β h P V)
        nlinarith [mul_nonneg ht.le (nonnegZ V), mul_nonneg ht.le
          ((abs_nonneg _).trans (signed_observation_envelope S β h F V) : 0 ≤ B V), hbound]
    _ ≤ ∫ V, 2*t*(B V-Z V)+2*Q V ∂prior G c := by
      apply setIntegral_le_integral hi
      exact Filter.Eventually.of_forall fun V =>
        add_nonneg (mul_nonneg (by positivity) (nonnegZ V)) (by positivity [nonnegQ V])
    _ = _ := by
      rw [integral_add hi₁ hi₂,
          integral_const_mul, integral_const_mul, integral_sub hb hz]
      dsimp only [B,Z,Q]
      rw [S.push_integral h _ hf.abs, S.push_integral h _ hf, S.push_integral h _ hp.abs]

#print axioms signed_observation_envelope
#print axioms signed_observation_exception
end OctoberRecovery
