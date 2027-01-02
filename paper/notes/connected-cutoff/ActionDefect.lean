import LocalOperator

/-! For a compact bilinear smear the commutator defect stops changing
at a radius depending only on the charge profile and the smear.
Bra and ket words, their lengths and their supports are unrestricted. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

def QuantumTheory.bilinearFlux (T : QuantumTheory) (w : ℂ) (α : Fin 2) (u : Bool)
    (f : 𝓢(Space,ℂ)) : T.domain →ₗ[ℂ] T.domain :=
  if u then w • ∑ ρ, ∑ σ, ∑ β,
    (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β • T.field (.strength ρ σ β) f
  else 0

def QuantumTheory.actionDefect (T : QuantumTheory) (z y w : ℂ) (α : Fin 2) (u : Bool)
    (f b : 𝓢(Space,ℂ)) : T.domain →ₗ[ℂ] T.domain :=
  (T.currentReg z y b α).comp (T.field (.bilinear u) f) -
    (T.field (.bilinear u) f).comp (T.currentReg z y b α) - T.bilinearFlux w α u f

namespace QuantumTheory

theorem bilinearFlux_inner (w : ℂ) (α : Fin 2) (u : Bool) (f : 𝓢(Space,ℂ))
    (ψ χ : T.domain) :
    ⟪(ψ:T.H),(T.bilinearFlux w α u f χ:T.H)⟫_ℂ =
      if u then w * ∑ ρ, ∑ σ, ∑ β, (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β *
        ⟪(ψ:T.H), T.field (.strength ρ σ β) f χ⟫_ℂ else 0 := by
  cases u <;> simp [bilinearFlux,LinearMap.sum_apply,inner_smul_right,inner_sum]

end QuantumTheory

namespace IsWightman
variable (hw : IsWightman T)
include hw

theorem actionDefect_adjoint (z y w : ℂ) (α : Fin 2) (u : Bool) (f b : 𝓢(Space,ℂ)) :
    T.adjointOnDomain (T.actionDefect z y w α u f b) := by
  have hJ : T.adjointOnDomain (T.currentReg z y b α) := fun ψ =>
    ⟨T.conjugateReg z y (chargeConjugateProfile b) α ψ,fun χ =>
      hw.supercurrent_adjoint z y 3 (Fin.castAdd 2 α) b _ (chargeConjugateProfile_apply b) χ ψ⟩
  have hF := hw.field_adjoint_on_domain (.bilinear u) f
  refine ((hJ.comp hF).sub (hF.comp hJ)).sub ?_
  unfold QuantumTheory.bilinearFlux
  split
  · apply QuantumTheory.adjointOnDomain.adjoint_smul
    exact QuantumTheory.adjointOnDomain.sum fun _ => QuantumTheory.adjointOnDomain.sum fun _ =>
      QuantumTheory.adjointOnDomain.sum fun _ => (hw.field_adjoint_on_domain _ _).adjoint_smul _
  · exact QuantumTheory.adjointOnDomain.zero

theorem actionDefect_local (z y w : ℂ) (α : Fin 2) (u : Bool) (f b c : 𝓢(Space,ℂ))
    (hs : ∀ x ∈ tsupport (b-c : 𝓢(Space,ℂ)), ∀ v ∈ tsupport f, lorentzForm (x-v) (x-v) < 0) :
    T.actionDefect z y w α u f b = T.actionDefect z y w α u f c := by
  apply LinearMap.ext
  intro x
  have he := hw.supercurrent_local z y 3 (Fin.castAdd 2 α) (b-c) (.bilinear u) f hs x
  simp only [hw.supercurrent_sub,chargeFieldSign,Field.fermionic,if_false,one_smul,map_sub] at he
  simp only [QuantumTheory.actionDefect,QuantumTheory.currentReg,LinearMap.sub_apply,
    LinearMap.comp_apply]
  exact congrArg (· - T.bilinearFlux w α u f x) (sub_eq_sub_iff_sub_eq_sub.mp he)

variable {h : ℕ → 𝓢(Space,ℂ)}

theorem actionDefect_stable (hh : IsChargeSequence h) {f : 𝓢(Space,ℂ)}
    (hf : HasCompactSupport f) :
    ∃ N : ℕ, ∀ R ≥ N, ∀ S ≥ N, ∀ z y w α u,
      T.actionDefect z y w α u f (h R) = T.actionDefect z y w α u f (h S) := by
  obtain ⟨N,hN⟩ := hh.spacelike_difference hh rfl hf
  exact ⟨N,fun R hR S hS z y w α u =>
    hw.actionDefect_local z y w α u f _ _ (hN R hR S hS)⟩

/-- At a fixed compact smear even pointwise vanishing in the two word
variables yields exact operator equality for all sufficiently large radii. -/
theorem actionDefect_zero (hh : IsChargeSequence h) {f : 𝓢(Space,ℂ)}
    (hf : HasCompactSupport f) {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum)
    (z y w : ℂ) (α : Fin 2) (u : Bool)
    (hward : ∀ v s : List (Field × 𝓢(Space,ℂ)),
      (∀ p ∈ v, HasCompactSupport p.2) → (∀ p ∈ s, HasCompactSupport p.2) →
      Tendsto (fun R => ⟪(T.word v Ω:T.H),
        (T.actionDefect z y w α u f (h R) (T.word s Ω):T.H)⟫_ℂ) atTop (𝓝 0)) :
    ∀ᶠ R in atTop, T.actionDefect z y w α u f (h R) = 0 := by
  obtain ⟨N,hN⟩ := hw.actionDefect_stable hh hf
  filter_upwards [eventually_ge_atTop N] with R hR
  apply hw.zero_on_compact_words hΩ (hw.actionDefect_adjoint _ _ _ _ _ _ _)
  intro v s hv hs
  refine tendsto_nhds_unique tendsto_const_nhds ((hward v s hv hs).congr' ?_)
  filter_upwards [eventually_ge_atTop N] with S hS
  rw [hN S hS R hR]

end IsWightman
end
end Paper
