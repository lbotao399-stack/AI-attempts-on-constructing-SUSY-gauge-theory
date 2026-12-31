import XuGap.RadialIntegral
import XuGap.ShellCharges

/-!
# Integrating a rescaled weight-two shell in logarithmic distance
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S a b c d : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

variable [CompleteSpace H] {M : ℝ → ℝ → ℝ → H →L[ℂ] H}

structure RadialShell (P : ℝ → H →L[ℂ] H) (Ω : H) (S : ℝ)
    (M : ℝ → ℝ → ℝ → H →L[ℂ] H) : Prop where
  integrable : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
    IntervalIntegrable (M E s) volume 0 (log E⁻¹)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
    ∀ t : ℝ, 0 < t → t ≤ log E⁻¹ → ‖M E s t‖ ≤ C * E^(3:ℝ) * √s * exp (-t)
  strict : ∀ s : ℝ, 0 < s → s ≤ S → ∀ t, 0 < t →
    Tendsto (fun E => ‖P E (M E s t Ω)‖ / E^(3:ℝ)) (𝓝[>] 0) (𝓝 0)

def radialSum (M : ℝ → ℝ → ℝ → H →L[ℂ] H) (E s : ℝ) :=
  ∫ t in (0:ℝ)..log E⁻¹, M E s t

theorem RadialShell.integrate (u : RadialShell P Ω S M)
    (hp : ∀ E : ℝ, 0 < E → ‖P E‖ ≤ 1) :
    ShellEstimate P Ω S 3 (1/2) (radialSum M) := by
  obtain ⟨C,hc,h⟩ := u.bound
  refine ⟨⟨C,hc,fun E he hu s hs ht => ?_⟩,fun s hs ht => ?_⟩
  · rw [← Real.sqrt_eq_rpow]
    exact radial_integral_bound (log_radius he hu) (by positivity) (h E he hu s hs ht)
  let F := fun E t => vacuumRead (P E) Ω (M E s t)
  have hi (E : ℝ) (he : 0 < E) (hu : E ≤ 1) :
      IntervalIntegrable (F E) volume 0 (log E⁻¹) :=
    ⟨(vacuumRead (P E) Ω).integrable_comp (u.integrable E he hu s hs ht).1,
     (vacuumRead (P E) Ω).integrable_comp (u.integrable E he hu s hs ht).2⟩
  have hb (E : ℝ) (he : 0 < E) (hu : E ≤ 1) (t : ℝ) (ht' : 0 < t) (ht'' : t ≤ log E⁻¹) :
      ‖F E t‖ ≤ C*√s*‖Ω‖ * exp (-t) * E^(3:ℝ) := by
    refine (vacuumRead_bound (M E s t) (hp E he) Ω).trans
      ((mul_le_mul_of_nonneg_right (h E he hu s hs ht t ht' ht'') (norm_nonneg _)).trans_eq ?_)
    ring
  have hz := radial_integral_strict (by positivity : 0 ≤ C*√s*‖Ω‖) hi hb (u.strict s hs ht)
  refine hz.congr' ?_
  filter_upwards [small_energy] with E he
  dsimp only [F, radialSum]
  rw [(vacuumRead (P E) Ω).intervalIntegral_comp_comm (u.integrable E he.1 he.2 s hs ht)]
  rfl

end XuGap
