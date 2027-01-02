import ChargeCorePair

/-! # One pair of charges for every spatial cutoff sharing the time test -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Paper
open Filter
open scoped SchwartzMap Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory} (Ω : T.domain)
local notation "V" => T.compactWordDomain Ω

private theorem compact_vac_limit {J : ℕ → T.domain →ₗ[ℂ] T.domain}
    {Q : V →ₗ[ℂ] V} (hq : CompactCurrentLimit Ω J Q) (h0 : Q (compactVacuum Ω) = 0)
    (x : V) :
    Tendsto (fun R => ⟪(x.val:T.H),(J R Ω:T.H)⟫_ℂ) atTop (𝓝 0) := by
  have he := hq x (compactVacuum Ω)
  rw [h0,Submodule.coe_zero,Submodule.coe_zero,inner_zero_right] at he
  exact he

namespace IsWightman

theorem compact_limit_unique_of_shell (hw : IsWightman T)
    {J K : ℕ → T.domain →ₗ[ℂ] T.domain}
    {Q P : V →ₗ[ℂ] V} (hQ : CompactCurrentLimit Ω J Q) (hP : CompactCurrentLimit Ω K P)
    (h0 : Q (compactVacuum Ω) = 0) (h0' : P (compactVacuum Ω) = 0)
    (hs : ∀ w : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ w, HasCompactSupport p.2) →
      ∀ᶠ R in atTop, J R (T.word w Ω) - chargeWordSign w • T.word w (J R Ω) =
        K R (T.word w Ω) - chargeWordSign w • T.word w (K R Ω)) :
    Q = P := by
  suffices he : ∀ x : T.domain, ∀ hx : x ∈ V, Q ⟨x,hx⟩ = P ⟨x,hx⟩ by
    exact LinearMap.ext fun x => he x.val x.property
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => exact (map_zero Q).trans (map_zero P).symm
  | add x y hx hy h1 h2 =>
    change Q (⟨x,hx⟩ + ⟨y,hy⟩) = P (⟨x,hx⟩ + ⟨y,hy⟩)
    rw [map_add,map_add,h1,h2]
  | smul a x hx h1 =>
    change Q (a • (⟨x,hx⟩:V)) = P (a • (⟨x,hx⟩:V))
    rw [map_smul,map_smul,h1]
  | mem x hx =>
    obtain ⟨w,hc,rfl⟩ := hx
    let v : V := ⟨T.word w Ω, Submodule.subset_span ⟨w,hc,rfl⟩⟩
    refine compact_test_ext Ω fun ψ => ?_
    let u : V := ⟨T.chargeAdjWord w ψ.val,
      QuantumTheory.compact_word_adjoint Ω w hc ψ.val ψ.property⟩
    have ha (x : T.domain) :
        ⟪(u.val:T.H),(x:T.H)⟫_ℂ = ⟪(ψ.val:T.H),(T.word w x:T.H)⟫_ℂ := by
      rw [← inner_conj_symm _ (T.word w x:T.H),hw.charge_adj_word,inner_conj_symm]
    have hJ := (hQ ψ v).sub ((compact_vac_limit Ω hQ h0 u).const_mul (chargeWordSign w))
    have hK := (hP ψ v).sub ((compact_vac_limit Ω hP h0' u).const_mul (chargeWordSign w))
    rw [mul_zero,sub_zero] at hJ hK
    refine tendsto_nhds_unique (hJ.congr' ?_) hK
    filter_upwards [hs w hc] with R hR
    simp only [ha]
    have he := congrArg (fun y : T.domain => ⟪(ψ.val:T.H),(y:T.H)⟫_ℂ) hR
    simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,inner_sub_right,
      inner_smul_right] at he
    exact he

end IsWightman

end
end Paper
