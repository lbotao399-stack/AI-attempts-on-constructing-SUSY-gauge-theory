import ChargeLimit.HeatControl

/-! Complex exponential multipliers on a compact frequency test can
be continued in every direction. No restriction on the spectral
support is needed at this stage. -/
noncomputable section
open SchwartzKernel Paper Filter Set Complex Metric
open scoped Topology ContDiff SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {φ : 𝓢(Bundle k,ℂ)} (hφ : HasCompactSupport (⇑φ))

def phase (hφ : HasCompactSupport (⇑φ)) (z : ComplexPoints k) : 𝓢(Bundle k,ℂ) :=
  (hφ.mul_right (f':=fun ξ => exp (exponent k z ξ))).toSchwartzMap
    ((φ.smooth ⊤).mul (exponent k z).contDiff.cexp)

lemma phase_apply (z : ComplexPoints k) (ξ : Bundle k) :
    phase hφ z ξ = φ ξ * exp (exponent k z ξ) := rfl

lemma phase_support (z : ComplexPoints k) :
    tsupport (phase hφ z) ⊆ tsupport φ := by
  intro ξ
  contrapose!
  intro h
  rw [notMem_tsupport_iff_eventuallyEq] at h ⊢
  filter_upwards [h] with x hx
  simp only [phase_apply,hx,Pi.zero_apply,zero_mul]

lemma phase_compact (z : ComplexPoints k) : HasCompactSupport (⇑(phase hφ z)) :=
  hφ.of_isClosed_subset (isClosed_tsupport _) (phase_support hφ z)

lemma phase_zero : phase hφ 0 = φ := by ext; simp [phase_apply]

lemma phase_add (z w : ComplexPoints k) :
    phase (phase_compact hφ z) w = phase hφ (z+w) := by
  ext
  simp only [phase_apply,map_add,add_apply,Complex.exp_add,mul_assoc]

theorem continuous_phase : Continuous (phase hφ) := by
  let Γ (a : ComplexPoints k × Bundle k) := φ a.2 * exp (exponent k a.1 a.2)
  have hg : ContDiff ℝ ∞ Γ := ((φ.smooth ⊤).comp contDiff_snd).mul (phase_smooth k).cexp
  refine continuous_family Γ hg _ (fun _ _ => rfl) fun _ =>
    ⟨_,hφ.isCompact,Eventually.of_forall fun z x hx => ?_⟩
  exact image_eq_zero_of_notMem_tsupport (fun he => hx (phase_support hφ z he))

theorem analytic_phase (F : Functional k) :
    Differentiable ℂ fun z => F (phase hφ z) :=
  differentiableOn_univ.mp (holomorphic_pairing (exponent k) isOpen_univ
    (continuous_phase hφ).continuousOn (g:=φ) (fun z _ => phase_apply hφ z) F)

end ChargeLimit.Heat
