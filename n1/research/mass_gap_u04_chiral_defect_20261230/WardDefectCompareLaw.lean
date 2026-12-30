import XuGap.WardDefectEnvelope
import XuGap.WardDefectIntegrate

/-!
# A finite-degree comparison of nonnegative expectations

The density is exactly the one underlying the original positive-mass
probability. The auxiliary quantity influences only the upper bound.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.Measured.Sea
namespace XuGap.WardDefect

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) (p q : ℕ) (b : ℝ)

theorem unraised (hm : 0 < m) (hp : 0 < p) :
    mass r.beta m p 0 b r.geometry.n = total r.geometry.n r.beta m := by
  apply Complex.ofReal_injective
  rw [mass_zero _ _ _ _ hp,WardGram.same_vacuum _ _ _ r.geometry.even hm.le hp,
    total_cast _ _ r.geometry.even]

theorem compare_law (hm : 0 < m) (hp : 0 < p)
    {f : r.gaugeConfig → ℝ} (hi : Integrable f (law r m))
    (hf : ∀ U, 0 ≤ f U) {C : ℝ}
    (hc : ∀ U, gaugeDensity r.beta U ≠ 0 → f U * ‖vacuum U m‖ ≤
      C * reference (WardGram.kernel U m) p q b) :
    Integrable f (law r m) ∧
    (∫ U, f U ∂law r m) ≤ C * mass r.beta m p q b r.geometry.n /
      total r.geometry.n r.beta m := by
  refine ⟨hi,?_⟩
  rw [marginal_real r m hm,mass,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (total_pos _ _ r.geometry.even hm).le
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun U =>
    mul_nonneg (density_sign _ _ r.geometry.even hm U) (hf U)))
    ((envelope_integrable _ _ _ _ _ hp).const_mul C)
  refine Filter.Eventually.of_forall ?_
  intro U
  dsimp only
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [density,envelope,hu]
  rw [density,mul_assoc,mul_comm (vacuum U m).re,envelope,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hf U)).trans (hc U hu))
    (density_nonneg _ _)

#print axioms XuGap.WardDefect.unraised
#print axioms XuGap.WardDefect.compare_law

end XuGap.WardDefect
