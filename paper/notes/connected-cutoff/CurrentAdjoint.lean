import ChargeGraph

/-! The adjoint supercurrent is built from the original target fields.
For complex profiles, adjunction also conjugates the profile. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section

def chargeConjugateProfile (f : 𝓢(Space,ℂ)) : 𝓢(Space,ℂ) :=
  f.postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem chargeConjugateProfile_apply (f : 𝓢(Space,ℂ)) (x : Space) :
    chargeConjugateProfile f x = star (f x) := rfl

def QuantumTheory.conjugateCurrent (T : QuantumTheory) (z y : ℂ)
    (μ α : Fin 4) (f : 𝓢(Space,ℂ)) : T.domain →ₗ[ℂ] T.domain :=
  ∑ ρ, ∑ σ, ∑ β, star
    ((z • (diracGamma ρ * diracGamma σ * diracGamma μ) +
      y • (diracGamma μ * diracGamma ρ * diracGamma σ)) α β) •
        (∑ l, conjugation (.strength ρ σ β) l • T.field l f)

variable {T : QuantumTheory}

namespace IsWightman

theorem supercurrent_adjoint (h : IsWightman T)
    (z y : ℂ) (μ α : Fin 4) (f g : 𝓢(Space,ℂ)) (hg : ∀ x, g x = star (f x))
    (ψ χ : T.domain) :
    ⟪(T.supercurrent z y μ α f ψ:T.H), (χ:T.H)⟫_ℂ =
      ⟪(ψ:T.H), (T.conjugateCurrent z y μ α g χ:T.H)⟫_ℂ := by
  simp only [QuantumTheory.supercurrent,QuantumTheory.conjugateCurrent,LinearMap.sum_apply,
    LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,h.adjoint _ f g ψ χ hg]
  rfl

end IsWightman

namespace IsWightman

theorem conjugateCurrent_adjoint (h : IsWightman T)
    (z y : ℂ) (μ α : Fin 4) (f g : 𝓢(Space,ℂ)) (hg : ∀ x, g x = star (f x))
    (ψ χ : T.domain) :
    ⟪(T.conjugateCurrent z y μ α f ψ:T.H), (χ:T.H)⟫_ℂ =
      ⟪(ψ:T.H), (T.supercurrent z y μ α g χ:T.H)⟫_ℂ := by
  have hf (x : Space) : f x = star (g x) := by rw [hg,star_star]
  have he := h.supercurrent_adjoint z y μ α g f hf χ ψ
  exact (inner_conj_symm _ _).symm.trans
    ((congrArg (starRingEnd ℂ) he.symm).trans (inner_conj_symm _ _))

end IsWightman

/-- A time-component cutoff in exactly the target spinor convention. -/
def QuantumTheory.currentReg (T : QuantumTheory) (z y : ℂ) (f : 𝓢(Space,ℂ))
    (α : Fin 2) : T.domain →ₗ[ℂ] T.domain :=
  T.supercurrent z y 3 (Fin.castAdd 2 α) f

def QuantumTheory.conjugateReg (T : QuantumTheory) (z y : ℂ) (f : 𝓢(Space,ℂ))
    (α : Fin 2) : T.domain →ₗ[ℂ] T.domain :=
  T.conjugateCurrent z y 3 (Fin.castAdd 2 α) f

/-- Keep the complex test function on the current next to the ket and use
the conjugate test function on the current next to the bra. -/
def QuantumTheory.mixedRegulated (T : QuantumTheory) (z y : ℂ)
    (g h : ℕ → 𝓢(Space,ℂ)) (α β : Fin 2) (ψ χ : T.domain) (r : ℕ × ℕ) : ℂ :=
  ⟪(ψ:T.H), (T.currentReg z y (h r.2) α (T.conjugateReg z y (g r.1) β χ):T.H)⟫_ℂ +
    ⟪(ψ:T.H), (T.conjugateReg z y (chargeConjugateProfile (g r.1)) β
      (T.currentReg z y (h r.2) α χ):T.H)⟫_ℂ

def QuantumTheory.sameRegulated (T : QuantumTheory) (z y : ℂ)
    (g h : ℕ → 𝓢(Space,ℂ)) (α β : Fin 2) (ψ χ : T.domain) (r : ℕ × ℕ) : ℂ :=
  ⟪(ψ:T.H), (T.currentReg z y (h r.2) α (T.currentReg z y (g r.1) β χ):T.H)⟫_ℂ +
    ⟪(ψ:T.H), (T.currentReg z y (chargeConjugateProfile (g r.1)) β
      (T.currentReg z y (h r.2) α χ):T.H)⟫_ℂ

end
end Paper
