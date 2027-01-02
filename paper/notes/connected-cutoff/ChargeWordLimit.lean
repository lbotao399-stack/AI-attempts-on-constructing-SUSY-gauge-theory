import ChargeCommutator
import ChargeUnique

/-! # Weak current limits on compactly smeared product vectors

Only weak convergence to zero on the reference vector is required.
The graded commutator already stabilizes on each compact word.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

namespace IsWightman

/-- Adjoints move a fixed field product across a matrix element. This
does not require the unbounded field operators to be continuous on H. -/
theorem word_weak_zero (hw : IsWightman T)
    (v : ℕ → T.domain) (hv : ∀ ψ : T.domain,
      Tendsto (fun R => ⟪(ψ:T.H),(v R:T.H)⟫_ℂ) atTop (𝓝 0))
    (w : List (Field × 𝓢(Space,ℂ))) (ψ : T.domain) :
    Tendsto (fun R => ⟪(ψ:T.H),(T.word w (v R):T.H)⟫_ℂ) atTop (𝓝 0) := by
  have h : ∀ u : List (Field × 𝓢(Space,ℂ)), ∀ χ : T.domain,
      Tendsto (fun R => ⟪(T.word u (v R):T.H),(χ:T.H)⟫_ℂ) atTop (𝓝 0) := by
    intro u
    induction u with
    | nil =>
      intro χ
      simpa only [QuantumTheory.word,List.foldr_nil,
        ← starRingEnd_apply,inner_conj_symm,map_zero] using (hv χ).star
    | cons p u ih =>
      obtain ⟨l,f⟩ := p
      intro χ
      let g : 𝓢(Space,ℂ) := f.postcompCLM Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
      have hg : ∀ x, g x = star (f x) := fun _ => rfl
      change Tendsto (fun R => ⟪(T.field l f (T.word u (v R)):T.H),(χ:T.H)⟫_ℂ) atTop (𝓝 0)
      simp_rw [hw.adjoint l f g _ χ hg]
      have ht : Tendsto (fun R => ∑ m, conjugation l m *
          ⟪(T.word u (v R):T.H), (T.field m g χ:T.H)⟫_ℂ)
          atTop (𝓝 (∑ m, conjugation l m * 0)) :=
        tendsto_finsetSum _ fun m _ => (ih (T.field m g χ)).const_mul (conjugation l m)
      simpa using ht
  simpa only [← starRingEnd_apply,inner_conj_symm,map_zero] using (h w ψ).star

end IsWightman

namespace IsWightman

theorem charge_word_limit (hw : IsWightman T)
    {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h)
    (z y : ℂ) (μ α : Fin 4) (Ω : T.domain)
    (hv : ∀ ψ : T.domain, Tendsto
      (fun R => ⟪(ψ:T.H),T.supercurrent z y μ α (h R) Ω⟫_ℂ) atTop (𝓝 0))
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    ∃ N : ℕ, ∀ S ≥ N, ∀ ψ : T.domain,
      Tendsto (fun R => ⟪(ψ:T.H), T.supercurrent z y μ α (h R) (T.word w Ω)⟫_ℂ) atTop
        (𝓝 ⟪(ψ:T.H), ((T.supercurrent z y μ α (h S) (T.word w Ω) -
          chargeWordSign w • T.word w (T.supercurrent z y μ α (h S) Ω) : T.domain) : T.H)⟫_ℂ) := by
  obtain ⟨N,hN⟩ := hw.charge_word_stabilizes hh hh rfl w hc
  refine ⟨N,fun S hS ψ => ?_⟩
  let d : T.domain := T.supercurrent z y μ α (h S) (T.word w Ω) -
    chargeWordSign w • T.word w (T.supercurrent z y μ α (h S) Ω)
  have ht := hw.word_weak_zero (fun R => T.supercurrent z y μ α (h R) Ω) hv w ψ
  have H := (ht.const_mul (chargeWordSign w)).const_add ⟪(ψ:T.H),(d:T.H)⟫_ℂ
  rw [mul_zero,add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop N] with R hR
  have he := sub_eq_iff_eq_add.mp (hN R hR S hS z y μ α Ω)
  rw [he,Submodule.coe_add,Submodule.coe_smul_of_tower,inner_add_right,inner_smul_right]

end IsWightman

namespace Supersymmetry

/-- For the target charges, each compact word applied to the vacuum
is sent back into the original common domain, with the stabilized
local graded commutator as an explicit representative. -/
theorem charge_word_action (S : Supersymmetry T) (hw : IsWightman T)
    {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h)
    (α : Fin 2) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    ∀ᶠ R in atTop, S.Q α (T.word w Ω) =
      ((T.supercurrent S.z S.y 3 (Fin.castAdd 2 α) (h R) (T.word w Ω) -
        chargeWordSign w • T.word w (T.supercurrent S.z S.y 3 (Fin.castAdd 2 α) (h R) Ω) :
          T.domain) : T.H) := by
  have hv : ∀ ψ : T.domain, Tendsto (fun R => ⟪(ψ:T.H),
      T.supercurrent S.z S.y 3 (Fin.castAdd 2 α) (h R) Ω⟫_ℂ) atTop (𝓝 0) := by
    intro ψ
    simpa only [(S.vacuum α Ω hΩ).1,inner_zero_right] using S.charge α h hh ψ Ω
  obtain ⟨N,hN⟩ := hw.charge_word_limit hh S.z S.y 3 (Fin.castAdd 2 α) Ω hv w hc
  filter_upwards [eventually_ge_atTop N] with R hR
  exact hw.charge_vector_unique
    (fun i => T.supercurrent S.z S.y 3 (Fin.castAdd 2 α) (h i) (T.word w Ω))
    (fun ψ => S.charge α h hh ψ (T.word w Ω)) (hN R hR)

end Supersymmetry

namespace Supersymmetry

theorem charge_word_mem (S : Supersymmetry T) (hw : IsWightman T)
    (α : Fin 2) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    S.Q α (T.word w Ω) ∈ T.domain := by
  obtain ⟨R,hR⟩ :=
    (S.charge_word_action hw chargeSequence_isChargeSequence α Ω hΩ w hc).exists
  rw [hR]
  exact Subtype.property _

end Supersymmetry

end
end Paper
