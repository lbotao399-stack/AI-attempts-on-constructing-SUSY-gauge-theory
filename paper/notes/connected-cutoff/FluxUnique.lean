import LocalOperator
import CurrentAdjoint

/-! # Uniqueness of a local flux by compact bra tests
Differences of finite current integrals act on the domain. Their
putative weak limit need have no domain invariance at all. -/
namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory} {Ω : T.domain}
set_option maxHeartbeats 1000000

theorem local_flux_weak_zero (hw : IsWightman T)
    (F : ℕ → T.domain →ₗ[ℂ] T.domain)
    (h0 : ∀ χ : T.domain, Tendsto (fun R => ⟪(Ω:T.H),(F R χ:T.H)⟫_ℂ) atTop (𝓝 0))
    (hl : ∀ (m : Field) (g : 𝓢(Space,ℂ)), HasCompactSupport g →
      ∀ᶠ R in atTop, ∀ χ : T.domain, T.field m g (F R χ) =
        chargeFieldSign m • F R (T.field m g χ))
    (v : List (Field × 𝓢(Space,ℂ))) (hv : ∀ p ∈ v, HasCompactSupport p.2) (χ : T.domain) :
    Tendsto (fun R => ⟪(T.word v Ω:T.H),(F R χ:T.H)⟫_ℂ) atTop (𝓝 0) := by
  induction v generalizing χ with
  | nil => exact h0 χ
  | cons p v ih =>
    obtain ⟨l,f⟩ := p
    let g := chargeConjugateProfile f
    have hg : HasCompactSupport g := by
      apply IsCompact.of_isClosed_subset (show HasCompactSupport f from hv (l,f) (by simp))
        (isClosed_tsupport _)
      apply closure_mono
      intro x hx hz
      change star (f x) ≠ 0 at hx
      exact hx (by rw [show f x = 0 from hz,star_zero])
    have hm (m : Field) : Tendsto (fun R => conjugation l m *
        ⟪(T.word v Ω:T.H),(T.field m g (F R χ):T.H)⟫_ℂ) atTop (𝓝 0) := by
      have ht := ((ih (fun p hp => hv p (List.mem_cons_of_mem _ hp)) (T.field m g χ)).const_mul
        (chargeFieldSign m)).const_mul (conjugation l m)
      rw [mul_zero,mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hl m g hg] with R hR
      rw [hR,Submodule.coe_smul_of_tower,inner_smul_right]
    change Tendsto (fun R => ⟪(T.field l f (T.word v Ω):T.H),(F R χ:T.H)⟫_ℂ) atTop (𝓝 0)
    simp_rw [hw.adjoint l f g _ _ (chargeConjugateProfile_apply f)]
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun m _ => hm m))

theorem local_flux_unique (hw : IsWightman T) (hΩ : (Ω:T.H) = T.vacuum)
    (F : ℕ → T.domain →ₗ[ℂ] T.domain)
    (h0 : ∀ χ : T.domain, Tendsto (fun R => ⟪(Ω:T.H),(F R χ:T.H)⟫_ℂ) atTop (𝓝 0))
    (hl : ∀ (m : Field) (g : 𝓢(Space,ℂ)), HasCompactSupport g →
      ∀ᶠ R in atTop, ∀ χ : T.domain, T.field m g (F R χ) =
        chargeFieldSign m • F R (T.field m g χ))
    (χ : T.domain) (y : T.H)
    (hy : ∀ ψ : T.domain, Tendsto (fun R => ⟪(ψ:T.H),(F R χ:T.H)⟫_ℂ) atTop
      (𝓝 ⟪(ψ:T.H),y⟫_ℂ)) : y = 0 :=
  hw.orthogonal_compact_words hΩ fun v hv => tendsto_nhds_unique
    (hy (T.word v Ω)) (hw.local_flux_weak_zero F h0 hl v hv χ)

end
end Paper.IsWightman
