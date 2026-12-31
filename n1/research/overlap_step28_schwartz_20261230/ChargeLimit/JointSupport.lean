import ChargeLimit.CompactSpectrum
import ChargeLimit.RadialApproximation

/-! The distribution is insensitive to changing a Schwartz function
away from the joint spectral cone. Agreement in a neighborhood of
each point is required, allowing distributions of positive order. -/
noncomputable section
open Paper Filter SchwartzKernel
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Tubes

variable {k : ℕ} {F : Functional k}

theorem Restricted.vanish (h : Restricted F) (φ : 𝓢(Bundle k,ℂ))
    (hz : ∀ ξ ∈ jointCone k, ∀ᶠ x in 𝓝 ξ, φ x = 0) : F φ = 0 := by
  let b := Physical.unitBump (Bundle k)
  let g : 𝓢(Bundle k,ℂ) :=
    (b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hg : g 0 = 1 := by
    change (b 0:ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),Complex.ofReal_one]
  have hc : HasCompactSupport (⇑g) := b.hasCompactSupport.comp_left
    (g:=Complex.ofReal) (by simp)
  apply tendsto_nhds_unique ((F.continuous.tendsto _).comp (radial_limit hg φ))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  symm
  refine h.compact _ (radial_compact hc φ (ne_of_gt ht)) ?_
  intro ξ hx hn
  refine (show ξ ∉ tsupport (radial g φ t) from ?_) hx
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [hz ξ hn] with x he
  rw [radial_apply,he,mul_zero]
  rfl

theorem Restricted.congr (h : Restricted F) {φ ψ : 𝓢(Bundle k,ℂ)}
    (he : ∀ ξ ∈ jointCone k, ∀ᶠ x in 𝓝 ξ, φ x = ψ x) : F φ = F ψ := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h.vanish _ fun ξ hξ => (he ξ hξ).mono fun _ hx => sub_eq_zero.mpr hx

end ChargeLimit.Tubes
