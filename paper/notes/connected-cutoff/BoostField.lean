import BoostEntry
import LorentzSmear
import CurrentAdjoint

/-! # Exact transformation of the finite time component of the current -/
namespace Paper
open Matrix
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

def currentCoefficient (z y : ℂ) (μ α : Fin 4) : Field → ℂ
  | .bilinear _ => 0
  | .strength r s b => currentMatrix z y r s μ α b

theorem boosted_coefficient (A : SpecialLinearGroup (Fin 2) ℂ) (z y : ℂ) (α : Fin 2) (m : Field) :
    (∑ ρ, ∑ σ, ∑ δ, currentMatrix z y ρ σ 3 (Fin.castAdd 2 α) δ *
      covariance A (.strength ρ σ δ) m) =
    ∑ μ, ∑ β : Fin 2, ((lorentz A⁻¹ 3 μ : ℂ) * (A⁻¹).val α β) *
      currentCoefficient z y μ (Fin.castAdd 2 β) m := by
  cases m with
  | strength r s b => exact boosted_current_entry A z y r s b α
  | bilinear u => simp [covariance,currentCoefficient]

private def fieldEnumeration : Bool ⊕ (Fin 4 × Fin 4 × Fin 4) ≃ Field where
  toFun
    | .inl u => .bilinear u
    | .inr (r,s,b) => .strength r s b
  invFun
    | .bilinear u => .inl u
    | .strength r s b => .inr (r,s,b)
  left_inv := by rintro (u | ⟨r,s,b⟩) <;> rfl
  right_inv := by intro m; cases m <;> rfl

variable {T : QuantumTheory}

theorem current_field_sum (z y : ℂ) (μ α : Fin 4) (f : 𝓢(Space,ℂ)) (ψ : T.domain) :
    (∑ m, currentCoefficient z y μ α m • (T.field m f ψ:T.H)) =
      (T.supercurrent z y μ α f ψ : T.H) := by
  rw [← fieldEnumeration.sum_comp,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [fieldEnumeration,Equiv.coe_fn_mk,currentCoefficient,zero_smul,
    Finset.sum_const_zero,zero_add,Fintype.sum_prod_type,QuantumTheory.supercurrent,
    LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  rfl

private theorem slide_sum {E : Type} [AddCommMonoid E] {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → ι → ι → κ → E) :
    (∑ i, ∑ j, ∑ k, ∑ l, v i j k l) = ∑ l, ∑ i, ∑ j, ∑ k, v i j k l := by
  rw [Finset.sum_comm (f:=fun l i => ∑ j, ∑ k, v i j k l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f:=fun l j => ∑ k, v i j k l)]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

namespace IsWightman

theorem boosted_current (hw : IsWightman T) (a : Space) (A : SpecialLinearGroup (Fin 2) ℂ)
    (z y : ℂ) (α : Fin 2) (f : 𝓢(Space,ℂ)) (ψ χ : T.domain) (he : T.poincare a A ψ = χ) :
    T.poincare a A (T.supercurrent z y 3 (Fin.castAdd 2 α) f ψ) =
      ∑ β : Fin 2, (A⁻¹).val α β • ∑ μ, (lorentz A⁻¹ 3 μ : ℂ) •
        (T.supercurrent z y μ (Fin.castAdd 2 β) (poincareSmear a A f) χ:T.H) := by
  let g := poincareSmear a A f
  have hr (m : Field) := hw.covariant a A m f g ψ χ (poincareSmear_apply a A f) he
  have hs (μ : Fin 4) (β : Fin 2) := current_field_sum z y μ (Fin.castAdd 2 β) g χ
  let v (ρ σ δ : Fin 4) (m : Field) := (currentMatrix z y ρ σ 3 (Fin.castAdd 2 α) δ *
    covariance A (.strength ρ σ δ) m) • (T.field m g χ:T.H)
  calc
    _ = ∑ ρ, ∑ σ, ∑ δ, ∑ m, v ρ σ δ m := by
      simp only [QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,
        Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,hr,Finset.smul_sum,
        v,mul_smul,currentMatrix]
    _ = ∑ m, ∑ ρ, ∑ σ, ∑ δ, v ρ σ δ m := slide_sum v
    _ = ∑ m, ∑ μ, ∑ β : Fin 2, ((lorentz A⁻¹ 3 μ : ℂ) * (A⁻¹).val α β) •
        (currentCoefficient z y μ (Fin.castAdd 2 β) m • (T.field m g χ:T.H)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [v,← Finset.sum_smul,boosted_coefficient,smul_smul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Field)) (t:=Finset.univ (α:=Fin 2))]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum,hs]
      simp only [Finset.smul_sum,smul_smul,mul_comm,g]

end IsWightman
end
end Paper
