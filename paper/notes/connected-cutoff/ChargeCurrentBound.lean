import ChargeSingleBound
import CurrentAdjoint

/-! # From one vacuum estimate to all compact word pairings -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Paper
open Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace
noncomputable section
variable {T : QuantumTheory}
namespace IsWightman

private def fieldVacuumMap (hw : IsWightman T) (l : Field) (Ω : T.domain) :
    𝓢(Space,ℂ) →ₗ[ℂ] T.domain where
  toFun f := T.field l f Ω
  map_add' f g := by simpa using hw.linear l 1 f g Ω
  map_smul' z f := by
    have h0 : T.field l 0 Ω = 0 := by
      have he := hw.linear l 1 0 0 Ω
      rw [one_smul,add_zero,one_smul] at he
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    simpa [h0] using hw.linear l z f 0 Ω

def currentVacuumMap (hw : IsWightman T) (z y : ℂ) (μ α : Fin 4) (Ω : T.domain) :
    𝓢(Space,ℂ) →ₗ[ℂ] T.domain :=
  ∑ ρ, ∑ σ, ∑ β, (z • (diracGamma ρ * diracGamma σ * diracGamma μ) +
    y • (diracGamma μ * diracGamma ρ * diracGamma σ)) α β •
      hw.fieldVacuumMap (.strength ρ σ β) Ω

def adjointVacuumMap (hw : IsWightman T) (z y : ℂ) (μ α : Fin 4) (Ω : T.domain) :
    𝓢(Space,ℂ) →ₗ[ℂ] T.domain :=
  ∑ ρ, ∑ σ, ∑ β, star ((z • (diracGamma ρ * diracGamma σ * diracGamma μ) +
    y • (diracGamma μ * diracGamma ρ * diracGamma σ)) α β) •
      (∑ l, conjugation (.strength ρ σ β) l • hw.fieldVacuumMap l Ω)

theorem currentVacuumMap_apply (hw : IsWightman T) (z y : ℂ) (μ α : Fin 4) (Ω : T.domain)
    (f : 𝓢(Space,ℂ)) :
    hw.currentVacuumMap z y μ α Ω f = T.supercurrent z y μ α f Ω := by
  simp only [currentVacuumMap,QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem currentVacuumMap_tempered (hw : IsWightman T)
    (z y : ℂ) (μ α : Fin 4) (Ω ψ : T.domain) :
    Continuous (fun f => ⟪(ψ:T.H),(hw.currentVacuumMap z y μ α Ω f:T.H)⟫_ℂ) := by
  simp only [currentVacuumMap_apply,QuantumTheory.supercurrent,LinearMap.sum_apply,
    LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,inner_sum,inner_smul_right]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => continuous_const.mul
      (hw.tempered _ _ _)

theorem currentVacuumMap_shift (hw : IsWightman T)
    (z y : ℂ) (μ α : Fin 4) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (a : Space) (f : 𝓢(Space,ℂ)) :
    T.poincare a 1 (hw.currentVacuumMap z y μ α Ω f) =
      hw.currentVacuumMap z y μ α Ω (chargeShift a f) := by
  have he (l : Field) := hw.field_shift a l f Ω Ω (by rw [hΩ,hw.vacuum_invariant])
  simp only [currentVacuumMap_apply,QuantumTheory.supercurrent,LinearMap.sum_apply,
    LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,he]

theorem adjointVacuumMap_apply (hw : IsWightman T) (z y : ℂ) (μ α : Fin 4) (Ω : T.domain)
    (f : 𝓢(Space,ℂ)) :
    hw.adjointVacuumMap z y μ α Ω f = T.conjugateCurrent z y μ α f Ω := by
  simp only [adjointVacuumMap,QuantumTheory.conjugateCurrent,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem adjointVacuumMap_tempered (hw : IsWightman T)
    (z y : ℂ) (μ α : Fin 4) (Ω ψ : T.domain) :
    Continuous (fun f => ⟪(ψ:T.H),(hw.adjointVacuumMap z y μ α Ω f:T.H)⟫_ℂ) := by
  simp only [adjointVacuumMap_apply,QuantumTheory.conjugateCurrent,LinearMap.sum_apply,
    LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,inner_sum,inner_smul_right]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => continuous_const.mul
      (continuous_finsetSum _ fun l _ => continuous_const.mul (hw.tempered _ _ _))

theorem adjointVacuumMap_shift (hw : IsWightman T)
    (z y : ℂ) (μ α : Fin 4) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (a : Space) (f : 𝓢(Space,ℂ)) :
    T.poincare a 1 (hw.adjointVacuumMap z y μ α Ω f) =
      hw.adjointVacuumMap z y μ α Ω (chargeShift a f) := by
  have he (l : Field) := hw.field_shift a l f Ω Ω (by rw [hΩ,hw.vacuum_invariant])
  simp only [adjointVacuumMap_apply,QuantumTheory.conjugateCurrent,LinearMap.sum_apply,
    LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,he]

theorem conjugateCurrent_center (hw : IsWightman T)
    (z y : ℂ) (μ α : Fin 4) (f : 𝓢(Space,ℂ)) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) :
    T.poincare 0 chargeSpinCenter (T.conjugateCurrent z y μ α f Ω) =
      -(T.conjugateCurrent z y μ α f Ω:T.H) := by
  have he (l : Field) := hw.field_center l f Ω Ω (by rw [hΩ,hw.vacuum_invariant])
  simp only [QuantumTheory.conjugateCurrent,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,he,← Finset.sum_neg_distrib,
    ← smul_neg]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun β _ => ?_
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  cases l <;> simp [conjugation,chargeFieldSign,Field.fermionic]

/-- No estimate is needed on the mixed correlation with the compact word.
The input on the vacuum is only a single scalar per radius and profile. -/
theorem charge_weak_of_linear (hw : IsWightman T)
    (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (J : 𝓢(Space,ℂ) →ₗ[ℂ] T.domain)
    (hJ : ∀ ψ : T.domain, Continuous (fun f => ⟪(ψ:T.H),(J f:T.H)⟫_ℂ))
    (hU : ∀ a f, T.poincare a 1 (J f) = J (chargeShift a f))
    (hS : ∀ f, T.poincare 0 chargeSpinCenter (J f) = -(J f:T.H))
    (hb : ∀ h, IsChargeSequence h → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      ‖(J (h R):T.H)‖^2 ≤ C*((R:ℝ)+1))
    {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h)
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    Tendsto (fun R => ⟪(T.word w Ω:T.H),(J (h R):T.H)⟫_ℂ) atTop (𝓝 0) := by
  rcases chargeSign_cases w with he|ho
  · have hz (f : 𝓢(Space,ℂ)) : ⟪(T.word w Ω:T.H),(J f:T.H)⟫_ℂ = 0 := by
      have ht := (T.poincare 0 chargeSpinCenter).inner_map_map (T.word w Ω:T.H) (J f:T.H)
      rw [hw.word_center w Ω hΩ,he,one_smul,hS,inner_neg_right] at ht
      exact neg_eq_self.mp ht
    simp_rw [hz]
    exact tendsto_const_nhds
  · obtain ⟨C,hC,hq⟩ := hb h hh
    obtain ⟨D,hD,hd⟩ := charge_increment_bound J hJ hU hb hh
    exact hw.charge_odd_weak w ho hc Ω hΩ (fun R => J (h R)) hC hD hq hd

end IsWightman
end
end Paper
