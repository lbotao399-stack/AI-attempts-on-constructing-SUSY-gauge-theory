import ChargeMovingAction
import ChargeDilation
import ChargeRapidWords

/-! # Moving one word past a regulated current -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Paper
open Filter
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)

namespace IsWightman

theorem rapid_current_error (hw : IsWightman T)
    (J : Test →ₗ[ℂ] T.domain)
    (hJ : ∀ ψ : T.domain, Continuous fun f => ⟪(ψ:T.H),(J f:T.H)⟫_ℂ)
    {h : ℕ → Test} (hh : IsChargeSequence h)
    {x : ℕ → T.domain} {v : T.domain} (hx : RapidWord T x v) :
    Tendsto (fun R => ⟪(x R:T.H),(J (h R):T.H)⟫_ℂ - ⟪(v:T.H),(J (h R):T.H)⟫_ℂ)
      atTop (𝓝 0) := by
  have hc : Continuous (fun f => (J f:T.H)) := by
    refine hw.strong_schwartz (T.domain.subtype.comp J) (fun χ => ?_)
    have he := (hJ χ).star
    simp only [← starRingEnd_apply,inner_conj_symm] at he
    exact he
  have ht := ((hc.tendsto _).comp (hh.rapid_smul hx.norm_tendsto)).norm
  simp only [Function.comp_def,map_zero,J.map_smul_of_tower,Submodule.coe_zero,norm_zero,
    Submodule.coe_smul_of_tower,norm_smul,norm_norm] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with R hR
  rw [dist_zero_right,← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans_lt hR

end IsWightman
end
end Paper

/-! # Weak vacuum pairings against an expanding local word -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Paper
open Filter
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)
local notation "Word" => List (Field × Test)

private theorem moving_vacuum_numeric {u v c d r s A B : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 1 ≤ s)
    (hA : u ≤ A) (hB : v ≤ B) (hl : s^20 ≤ r) (hr : r < 2^20*s^20) :
    2*((u+v)*(c*r)/(s^8)^3 + u*(d/r * (3*(4*(2*s)+1)^2*(s^8)^2))) ≤
      2*((A+B)*c*2^20/s^4 + A*d*3*9^2/s^2) := by
  have hs' := zero_lt_one.trans_le hs
  have hA' := hu.trans hA
  have hB' := hv.trans hB
  have hx := (pow_pos hs' 20).trans_le hl
  have h9 : 4*(2*s)+1 ≤ 9*s := by linarith
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · calc
      _ ≤ (A+B)*(c*(2^20*s^20))/(s^8)^3 := by gcongr
      _ = _ := by field_simp
  · calc
      _ ≤ A*(d/s^20 * (3*(9*s)^2*(s^8)^2)) := by gcongr
      _ = _ := by field_simp

namespace IsWightman

theorem moving_vacuum_odd (hw : IsWightman T) (w : Word) (ho : chargeWordSign w = -1)
    (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) (q : ℕ → T.H)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq : ∀ᶠ R in atTop, ‖q R‖^2 ≤ C*((R:ℝ)+1))
    (hd : ∀ᶠ R in atTop, ∀ a : Space, a 3 = 0 →
      ‖T.poincare a 1 (q R) - q R‖^2 ≤ D/((R:ℝ)+1)*‖a‖^2) :
    Tendsto (fun R => ⟪(T.word (truncateChargeWord R w) Ω:T.H),q R⟫_ℂ)
      atTop (𝓝 0) := by
  let A := ‖(T.word w Ω:T.H)‖^2+1
  let B := ‖(T.chargeAdjWord w Ω:T.H)‖^2+1
  have hA : ∀ᶠ R in atTop, ‖(T.word (truncateChargeWord R w) Ω:T.H)‖^2 < A :=
    (((((RapidWord.fixed T Ω).word hw w).tendsto []).norm).pow 2).eventually
      (gt_mem_nhds (lt_add_one _))
  have hB : ∀ᶠ R in atTop, ‖(T.chargeAdjWord (truncateChargeWord R w) Ω:T.H)‖^2 < B :=
    (((((RapidWord.fixed T Ω).adjWord hw w).tendsto []).norm).pow 2).eventually
      (gt_mem_nhds (lt_add_one _))
  have ht : Tendsto (fun R => 2*((A+B)*C*2^20/(chargeScale R:ℝ)^4 +
      A*D*3*9^2/(chargeScale R:ℝ)^2)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x:=(A+B)*C*2^20)).div_atTop
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp chargeScale_tendsto)
    have h2 := (tendsto_const_nhds (x:=A*D*3*9^2)).div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp chargeScale_tendsto)
    simpa only [Function.comp_apply,add_zero,mul_zero] using! (h1.add h2).const_mul (2:ℝ)
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [hA,hB,hq,hd,ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))]
    with R hA' hB' hq' hd' hR
  rw [dist_zero_right]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  have hs := chargeScale_spec R
  have hn : 0 < chargeScale R := by exact_mod_cast zero_lt_one.trans_le hs.1
  have ha := hw.charge_average_bound (truncateChargeWord R w)
    ((truncateChargeWord_sign R w).trans ho) Ω hΩ (by positivity) (truncateChargeWord_support R w)
    (q R) (by positivity) hd' ((chargeScale R)^8) (by positivity)
  rw [Nat.cast_pow] at ha
  refine lt_of_le_of_lt (ha.trans (le_trans ?_
    (moving_vacuum_numeric (sq_nonneg _) (sq_nonneg _) hC hD hs.1 hA'.le hB'.le
      hs.2.1 hs.2.2))) hR
  gcongr

end IsWightman
end
end Paper

/-! # The regulated vacuum pairing on every Schwartz word -/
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

theorem schwartz_vacuum_word (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (hb : ∀ h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1))
    {h : ℕ → Test} (hh : IsChargeSequence h) (w : Word) :
    Tendsto (fun R => ⟪(T.word w Ω:T.H),(T.currentReg z y (h R) α Ω:T.H)⟫_ℂ)
      atTop (𝓝 0) := by
  rcases chargeSign_cases w with he|ho
  · unfold QuantumTheory.currentReg
    simp_rw [hw.even_supercurrent_zero w he z y _ _ _ Ω hΩ]
    exact tendsto_const_nhds
  let J := hw.currentVacuumMap z y 3 (Fin.castAdd 2 α) Ω
  have hJ : ∀ ψ : T.domain, Continuous fun f => ⟪(ψ:T.H),(J f:T.H)⟫_ℂ :=
    hw.currentVacuumMap_tempered _ _ _ _ _
  have hq : ∀ g, IsChargeSequence g → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      ‖(J (g R):T.H)‖^2 ≤ C*((R:ℝ)+1) := by
    intro g hg
    obtain ⟨C,hC,hg'⟩ := hb g hg
    refine ⟨C,hC,?_⟩
    filter_upwards [hg'] with R hR
    rw [hw.vacuum_mixed_diag _ _ _ _ hg] at hR
    unfold J
    rw [currentVacuumMap_apply]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hR
  obtain ⟨C,hC,hq'⟩ := hq h hh
  obtain ⟨D,hD,hd⟩ := charge_increment_bound J hJ
    (hw.currentVacuumMap_shift _ _ _ _ Ω hΩ) hq hh
  have H := hw.moving_vacuum_odd w ho Ω hΩ (fun R => J (h R)) hC hD hq' hd
  have he := hw.rapid_current_error J hJ hh ((RapidWord.fixed T Ω).word hw w)
  have ht := H.sub he
  unfold J at ht
  simp only [currentVacuumMap_apply,sub_sub_cancel,sub_zero] at ht
  exact ht

theorem schwartz_vacuum (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (hspan : ∀ x : T.domain, x ∈ Submodule.span ℂ {v : T.domain | ∃ w, v = T.word w Ω})
    (hb : ∀ h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1))
    {h : ℕ → Test} (hh : IsChargeSequence h) (x : T.domain) :
    Tendsto (fun R => ⟪(x:T.H),(T.currentReg z y (h R) α Ω:T.H)⟫_ℂ) atTop (𝓝 0) := by
  induction hspan x using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    exact hw.schwartz_vacuum_word z y α Ω hΩ hb hh w
  | zero => simp
  | add x y _ _ hx hy => simpa only [Submodule.coe_add,inner_add_left,add_zero] using hx.add hy
  | smul a x _ hx =>
    simpa only [Submodule.coe_smul_of_tower,inner_smul_left,mul_zero] using
      hx.const_mul (starRingEnd ℂ a)

end IsWightman
end
end Paper

/-! # Fixed-profile supercurrent convergence on the full Schwartz-word domain

Only one of the two vectors has to be approximated. The fixed bra is
kept unchanged, so its adjoint cutoff is tested on a *fixed* domain
vector throughout. No uniform graph bound for the regulated operators
is required.
-/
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

theorem schwartz_charge_word (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (hspan : ∀ x : T.domain, x ∈ Submodule.span ℂ {v : T.domain | ∃ w, v = T.word w Ω})
    (hb : ∀ h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1))
    (A Astar : T.domain →ₗ[ℂ] T.H)
    (ha : ∀ ψ χ : T.domain, ⟪Astar ψ,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),A χ⟫_ℂ)
    (h0 : A Ω = 0) {h : ℕ → Test} (hh : IsChargeSequence h)
    (hlim : ∀ ψ χ : T.domain, ψ ∈ T.compactWordDomain Ω → χ ∈ T.compactWordDomain Ω →
      Tendsto (fun R => ⟪(ψ:T.H),(T.currentReg z y (h R) α χ:T.H)⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H),A χ⟫_ℂ))
    (ψ : T.domain) (w : Word) :
    Tendsto (fun R => ⟪(ψ:T.H),(T.currentReg z y (h R) α (T.word w Ω):T.H)⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),A (T.word w Ω)⟫_ℂ) := by
  let X (R : ℕ) := T.word (truncateChargeWord R w) Ω
  let x := T.word w Ω
  let J (R : ℕ) := T.currentReg z y (h R) α
  have hx := (RapidWord.fixed T Ω).word hw w
  have ht : Tendsto (fun R => ⟪(ψ:T.H), A (X R)⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),A x⟫_ℂ) := by
    simp_rw [← ha]
    exact tendsto_const_nhds.inner (hx.tendsto [])
  have hW : Tendsto (fun R => ⟪(ψ:T.H),(T.word (truncateChargeWord R w) (J R Ω):T.H)⟫_ℂ)
      atTop (𝓝 0) := by
    have he := hw.rapid_current_error _ (hw.currentVacuumMap_tempered z y 3 (Fin.castAdd 2 α) Ω)
      hh ((RapidWord.fixed T ψ).adjWord hw w)
    simp only [currentVacuumMap_apply] at he
    have hv := hw.schwartz_vacuum z y α Ω hΩ hspan hb hh (T.chargeAdjWord w ψ)
    unfold QuantumTheory.currentReg at hv
    have htotal := he.add hv
    simp only [sub_add_cancel,add_zero] at htotal
    refine htotal.congr (fun R => ?_)
    rw [← inner_conj_symm (ψ:T.H),hw.charge_adj_word,inner_conj_symm]
    rfl
  have herr : Tendsto (fun R => ⟪(ψ:T.H),(J R (X R):T.H)⟫_ℂ - ⟪(ψ:T.H),(J R x:T.H)⟫_ℂ)
      atTop (𝓝 0) := by
    have he := hw.rapid_current_error _ (hw.adjointVacuumMap_tempered z y 3 (Fin.castAdd 2 α) ψ)
      hh hx
    simp only [adjointVacuumMap_apply] at he
    have ht' := he.star
    simp only [← starRingEnd_apply,map_sub,map_zero,inner_conj_symm] at ht'
    refine ht'.congr (fun R => ?_)
    rw [hw.conjugateCurrent_adjoint _ _ _ _ _ _ (hh.real_profile R),
      hw.conjugateCurrent_adjoint _ _ _ _ _ _ (hh.real_profile R)]
    rfl
  have H := (ht.add (hW.const_mul (chargeWordSign w))).sub herr
  rw [mul_zero,add_zero,sub_zero] at H
  refine H.congr' ?_
  filter_upwards [hw.current_moving_action z y α Ω hΩ A h0 hh hlim w] with R hR
  change ⟪(ψ:T.H),A (X R)⟫_ℂ + chargeWordSign w *
    ⟪(ψ:T.H),(T.word (truncateChargeWord R w) (J R Ω):T.H)⟫_ℂ -
    (⟪(ψ:T.H),(J R (X R):T.H)⟫_ℂ - ⟪(ψ:T.H),(J R x:T.H)⟫_ℂ) =
    ⟪(ψ:T.H),(J R x:T.H)⟫_ℂ
  rw [hR,inner_add_right,inner_smul_right]
  exact sub_sub_cancel _ _

/-- The current cutoff converges for every pair in the algebraic
Schwartz-word domain from the compact limit and the diagonal vacuum bound.
There is no assumption about the size of the current on a moving vector. -/
theorem schwartz_charge (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (hspan : ∀ x : T.domain, x ∈ Submodule.span ℂ {v : T.domain | ∃ w, v = T.word w Ω})
    (hb : ∀ h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C*((R:ℝ)+1))
    (A Astar : T.domain →ₗ[ℂ] T.H)
    (ha : ∀ ψ χ : T.domain, ⟪Astar ψ,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),A χ⟫_ℂ)
    (h0 : A Ω = 0) {h : ℕ → Test} (hh : IsChargeSequence h)
    (hlim : ∀ ψ χ : T.domain, ψ ∈ T.compactWordDomain Ω → χ ∈ T.compactWordDomain Ω →
      Tendsto (fun R => ⟪(ψ:T.H),(T.currentReg z y (h R) α χ:T.H)⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H),A χ⟫_ℂ))
    (ψ χ : T.domain) :
    Tendsto (fun R => ⟪(ψ:T.H),(T.currentReg z y (h R) α χ:T.H)⟫_ℂ)
      atTop (𝓝 ⟪(ψ:T.H),A χ⟫_ℂ) := by
  induction hspan χ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    exact hw.schwartz_charge_word z y α Ω hΩ hspan hb A Astar ha h0 hh hlim ψ w
  | zero => simp
  | add x y _ _ hx hy =>
    simpa only [map_add,Submodule.coe_add,inner_add_right] using hx.add hy
  | smul a x _ hx =>
    simpa only [map_smul,Submodule.coe_smul_of_tower,inner_smul_right] using hx.const_mul a

end IsWightman
end
end Paper
