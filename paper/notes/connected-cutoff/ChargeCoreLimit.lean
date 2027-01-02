import ChargeCoreDomain

/-! # Weak current limits as genuine endomorphisms of the local polynomial domain -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper
open Filter
open scoped SchwartzMap Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory} (Ω : T.domain)
local notation "V" => T.compactWordDomain Ω

def compactVacuum : V := ⟨Ω,QuantumTheory.compact_word_vacuum Ω⟩

def CompactCurrentLimit (J : ℕ → T.domain →ₗ[ℂ] T.domain) (Q : V →ₗ[ℂ] V) : Prop :=
  ∀ ψ χ : V, Tendsto (fun R => ⟪(ψ.val:T.H),(J R χ.val:T.H)⟫_ℂ)
    atTop (𝓝 ⟪(ψ.val:T.H),((Q χ).val:T.H)⟫_ℂ)

theorem compact_test_ext {x y : V}
    (h : ∀ ψ : V, ⟪(ψ.val:T.H),(x.val:T.H)⟫_ℂ = ⟪(ψ.val:T.H),(y.val:T.H)⟫_ℂ) :
    x = y := by
  have he := sub_eq_zero.mpr (h (x-y))
  rw [← inner_sub_right] at he
  change ⟪(x.val:T.H) - (y.val:T.H),(x.val:T.H) - (y.val:T.H)⟫_ℂ = 0 at he
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp he)))

namespace CompactCurrentLimit

theorem unique {J : ℕ → T.domain →ₗ[ℂ] T.domain}
    {Q P : V →ₗ[ℂ] V} (hQ : CompactCurrentLimit Ω J Q) (hP : CompactCurrentLimit Ω J P) :
    Q = P := by
  apply LinearMap.ext; intro χ
  exact compact_test_ext Ω fun ψ => tendsto_nhds_unique (hQ ψ χ) (hP ψ χ)

end CompactCurrentLimit

private theorem compact_weak_linear
    (J : ℕ → T.domain →ₗ[ℂ] T.domain)
    (h : ∀ χ : T.domain, χ ∈ V → ∃ x : V, ∀ ψ : V,
      Tendsto (fun R => ⟪(ψ.val:T.H),(J R χ:T.H)⟫_ℂ) atTop
        (𝓝 ⟪(ψ.val:T.H),(x.val:T.H)⟫_ℂ)) :
    ∃ Q : V →ₗ[ℂ] V, CompactCurrentLimit Ω J Q := by
  choose F hF using fun χ : V => h χ.val χ.property
  refine ⟨{ toFun := F, map_add' := ?_, map_smul' := ?_ },fun ψ χ => hF χ ψ⟩
  · intro x y
    refine compact_test_ext Ω fun ψ => tendsto_nhds_unique (hF (x+y) ψ) ?_
    simpa only [Submodule.coe_add,map_add,inner_add_right] using (hF x ψ).add (hF y ψ)
  · intro a x
    refine compact_test_ext Ω fun ψ => tendsto_nhds_unique (hF (a • x) ψ) ?_
    simpa only [Submodule.coe_smul_of_tower,map_smul,inner_smul_right,RingHom.id_apply]
      using (hF x ψ).const_mul a

private theorem compact_weak_span (q : ℕ → T.domain)
    (h : ∀ w : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (fun R => ⟪(T.word w Ω:T.H),(q R:T.H)⟫_ℂ) atTop (𝓝 0))
    (x : T.domain) (hx : x ∈ V) :
    Tendsto (fun R => ⟪(x:T.H),(q R:T.H)⟫_ℂ) atTop (𝓝 0) := by
  induction hx using Submodule.span_induction with
  | mem v hv => obtain ⟨w,hw,rfl⟩ := hv; exact h w hw
  | zero => simp
  | add x y _ _ hx hy => simpa only [Submodule.coe_add,inner_add_left,add_zero] using hx.add hy
  | smul a x _ hx =>
    simpa only [Submodule.coe_smul_of_tower,inner_smul_left,mul_zero] using
      hx.const_mul (starRingEnd ℂ a)

namespace IsWightman

/-- Stabilization of graded commutators and vacuum matrix elements on
local words suffice to construct a unique linear charge on the full span.
No prior operator Q or convergence statement off this span enters. -/
theorem compact_charge_from_vacuum (hw : IsWightman T)
    (J : ℕ → T.domain →ₗ[ℂ] T.domain)
    (hc : ∀ R x, x ∈ V → J R x ∈ V)
    (hv : ∀ w : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ w, HasCompactSupport p.2) →
      Tendsto (fun R => ⟪(T.word w Ω:T.H),(J R Ω:T.H)⟫_ℂ) atTop (𝓝 0))
    (hs : ∀ w : List (Field × 𝓢(Space,ℂ)), (∀ p ∈ w, HasCompactSupport p.2) →
      ∃ S, ∀ R ≥ S, J R (T.word w Ω) - chargeWordSign w • T.word w (J R Ω) =
        J S (T.word w Ω) - chargeWordSign w • T.word w (J S Ω)) :
    ∃ Q : V →ₗ[ℂ] V, CompactCurrentLimit Ω J Q ∧ Q (compactVacuum Ω) = 0 := by
  have hzero := compact_weak_span Ω _ hv
  suffices h : ∃ Q : V →ₗ[ℂ] V, CompactCurrentLimit Ω J Q by
    obtain ⟨Q,hQ⟩ := h
    refine ⟨Q,hQ,compact_test_ext Ω fun ψ => ?_⟩
    simpa only [Submodule.coe_zero,inner_zero_right] using
      tendsto_nhds_unique (hQ ψ (compactVacuum Ω)) (hzero ψ.val ψ.property)
  apply compact_weak_linear Ω J
  intro x hx
  induction hx using Submodule.span_induction with
  | zero =>
    refine ⟨0,fun ψ => ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u+v,fun ψ => ?_⟩
    simpa only [Submodule.coe_add,map_add,inner_add_right] using (hu ψ).add (hv ψ)
  | smul a x _ hx =>
    obtain ⟨u,hu⟩ := hx
    refine ⟨a • u,fun ψ => ?_⟩
    simpa only [Submodule.coe_smul_of_tower,map_smul,inner_smul_right] using (hu ψ).const_mul a
  | mem x hx =>
    obtain ⟨w,hc',rfl⟩ := hx
    obtain ⟨S,hS⟩ := hs w hc'
    let d : V := ⟨J S (T.word w Ω) - chargeWordSign w • T.word w (J S Ω),
      Submodule.sub_mem _ (hc _ _ (Submodule.subset_span ⟨w,hc',rfl⟩))
        (Submodule.smul_mem _ _ (QuantumTheory.compact_word_product Ω w hc' _
          (hc _ _ (QuantumTheory.compact_word_vacuum Ω))))⟩
    refine ⟨d,fun ψ => ?_⟩
    have ht : Tendsto (fun R => ⟪(ψ.val:T.H),(T.word w (J R Ω):T.H)⟫_ℂ)
        atTop (𝓝 0) := by
      have he := hzero _ (QuantumTheory.compact_word_adjoint Ω w hc' ψ.val ψ.property)
      have ha (R : ℕ) :
          ⟪(ψ.val:T.H),(T.word w (J R Ω):T.H)⟫_ℂ =
            ⟪(T.chargeAdjWord w ψ.val:T.H),(J R Ω:T.H)⟫_ℂ := by
        rw [← inner_conj_symm,hw.charge_adj_word,inner_conj_symm]
      simp_rw [ha]
      exact he
    have H := (ht.const_mul (chargeWordSign w)).const_add ⟪(ψ.val:T.H),(d.val:T.H)⟫_ℂ
    rw [mul_zero,add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop S] with R hR
    rw [sub_eq_iff_eq_add.mp (hS R hR),Submodule.coe_add,Submodule.coe_smul_of_tower,
      inner_add_right,inner_smul_right]

end IsWightman

end
end Paper
