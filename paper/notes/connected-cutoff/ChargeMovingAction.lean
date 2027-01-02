import ChargeMovingShell

/-! # Applying the limiting charge at the moving compact cutoff -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Paper
open Filter
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)
local notation "Word" => List (Field × Test)

namespace IsWightman

private theorem current_swap_exact (hw : IsWightman T) (w : Word)
    (z y : ℂ) (α : Fin 2) (f : Test) (Ω : T.domain)
    (hs : ∀ p ∈ w, ∀ x ∈ tsupport f, ∀ u ∈ tsupport p.2, lorentzForm (x-u) (x-u) < 0) :
    T.currentReg z y f α (T.word w Ω) =
      chargeWordSign w • T.word w (T.currentReg z y f α Ω) := by
  induction w with
  | nil => rw [chargeWordSign,one_smul]; rfl
  | cons p w ih =>
    obtain ⟨l,g⟩ := p
    have hi := ih fun q hq => hs q (List.mem_cons_of_mem _ hq)
    change T.currentReg z y f α (T.field l g (T.word w Ω)) =
      (chargeFieldSign l * chargeWordSign w) • T.field l g (T.word w (T.currentReg z y f α Ω))
    unfold QuantumTheory.currentReg at *
    rw [hw.supercurrent_local _ _ _ _ _ _ _ (hs (l,g) (by simp)),hi,map_smul,mul_smul]

theorem current_moving_action (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (A : T.domain →ₗ[ℂ] T.H) (h0 : A Ω = 0)
    {h : ℕ → Test} (hh : IsChargeSequence h)
    (hlim : ∀ ψ χ : T.domain, ψ ∈ T.compactWordDomain Ω → χ ∈ T.compactWordDomain Ω →
      Tendsto (fun R => ⟪(ψ:T.H),(T.currentReg z y (h R) α χ:T.H)⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H),A χ⟫_ℂ)) (w : Word) :
    ∀ᶠ R in atTop,
      (T.currentReg z y (h R) α (T.word (truncateChargeWord R w) Ω):T.H) =
        A (T.word (truncateChargeWord R w) Ω) +
        chargeWordSign w • (T.word (truncateChargeWord R w) (T.currentReg z y (h R) α Ω):T.H) := by
  filter_upwards [hh.moving_spacelike] with R hR
  let v := truncateChargeWord R w
  let J (n : ℕ) := T.currentReg z y (h n) α
  have hc : ∀ p ∈ v, HasCompactSupport p.2 := truncateChargeWord_compact R w
  have hv : T.word v Ω ∈ T.compactWordDomain Ω := Submodule.subset_span ⟨v,hc,rfl⟩
  have he (S : ℕ) (hS : S ≥ R) :
      J S (T.word v Ω) - chargeWordSign w • T.word v (J S Ω) =
        J R (T.word v Ω) - chargeWordSign w • T.word v (J R Ω) := by
    have hx := hw.current_swap_exact v z y α (h S-h R) Ω
      (fun p hp x hx u hu => hR S hS x hx u (truncateChargeWord_support R w p hp _ hu))
    have hsub (a b : T.domain) : T.word v (a-b) = T.word v a - T.word v b := by
      simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using T.word_linear v (-1) b a
    unfold QuantumTheory.currentReg at hx
    rw [hw.supercurrent_sub,hw.supercurrent_sub,hsub,smul_sub,
      show chargeWordSign v = _ from truncateChargeWord_sign R w] at hx
    exact sub_eq_sub_iff_sub_eq_sub.mp hx
  apply sub_eq_iff_eq_add.mp
  apply (hw.compact_word_dense hΩ).eq_of_inner_right ℂ
  rintro _ ⟨ψ,hψ,rfl⟩
  have hψ' := QuantumTheory.compact_word_adjoint Ω v hc ψ hψ
  have ht := hlim _ _ hψ' (QuantumTheory.compact_word_vacuum Ω)
  rw [h0,inner_zero_right] at ht
  have H := (hlim _ _ hψ hv).sub (ht.const_mul (chargeWordSign w))
  rw [mul_zero,sub_zero] at H
  refine tendsto_nhds_unique tendsto_const_nhds (H.congr' ?_)
  filter_upwards [eventually_ge_atTop R] with S hS
  have ha (χ : T.domain) :
      ⟪(T.chargeAdjWord v ψ:T.H),(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),(T.word v χ:T.H)⟫_ℂ := by
    rw [← inner_conj_symm _ (T.word v χ:T.H),hw.charge_adj_word,inner_conj_symm]
  have h' := congrArg (fun x : T.domain => ⟪(ψ:T.H),(x:T.H)⟫_ℂ) (he S hS)
  simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,inner_sub_right,
    inner_smul_right] at h'
  rw [ha,inner_sub_right,inner_smul_right]
  exact h'

end IsWightman
end
end Paper
