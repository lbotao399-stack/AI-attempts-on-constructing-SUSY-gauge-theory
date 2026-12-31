import WardLib.Reducible
import WardProof.UnitaryDense

/-! Polynomiality of the conjugation action, expressed without a basis choice in the hypotheses. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

abbrev G := SL2 × SL2

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def spread (f : V →ₗ[ℂ] ℂ) : W →ₗ[ℂ] (V →ₗ[ℂ] W) where
  toFun w := f.smulRight w
  map_add' w x := by ext v; simp [LinearMap.smulRight_apply,smul_add]
  map_smul' a w := by ext v; simp [LinearMap.smulRight_apply,smul_comm (f v) a]

theorem pol_hom [FiniteDimensional ℂ V] {y : G → V →ₗ[ℂ] W}
    (h : ∀ v (l : W →ₗ[ℂ] ℂ), Pol fun g => l (y g v)) (L : (V →ₗ[ℂ] W) →ₗ[ℂ] ℂ) :
    Pol fun g => L (y g) := by
  obtain ⟨d,b,c,_,u⟩ := coord (⊤ : Submodule ℂ V)
  have e (g) : y g = ∑ i, spread (c i) (y g (b i)) := by
    ext v
    conv_lhs => rw [u v (Submodule.mem_top)]
    simp only [map_sum,map_smul,LinearMap.sum_apply,spread,LinearMap.coe_mk,AddHom.coe_mk,
      LinearMap.smulRight_apply]
  have t (g) : L (y g) = ∑ i, L (spread (c i) (y g (b i))) := by
    conv_lhs => rw [e]
    rw [map_sum]
  simp only [t]
  exact Pol.sum _ fun i => h (b i) (L ∘ₗ spread (c i))

variable (ρ : G →* Module.End ℂ V)

def act (g : G) : Module.End ℂ (Module.End ℂ V) where
  toFun J := ρ g ∘ₗ J ∘ₗ ρ g⁻¹
  map_add' J K := by ext v; simp
  map_smul' a J := by ext v; simp

theorem act_pol [FiniteDimensional ℂ V] (P : PolRep ρ)
    (L : Module.End ℂ (Module.End ℂ V) →ₗ[ℂ] ℂ) :
    Pol fun g => L (act ρ g) := by
  refine pol_hom (fun J => pol_hom (fun v l => ?_)) L
  obtain ⟨d,b,c,_,u⟩ := coord (⊤ : Submodule ℂ V)
  have e (g : G) : l (act ρ g J v) = ∑ i, c i (ρ g⁻¹ v) * l (ρ g (J (b i))) := by
    change l (ρ g (J (ρ g⁻¹ v))) = _
    conv_lhs => rw [u (ρ g⁻¹ v) Submodule.mem_top]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp only [e]
  exact Pol.sum _ fun i => (P v (c i)).inv.mul (P _ l)

end FrameRotations

#print axioms FrameRotations.pol_hom
#print axioms FrameRotations.act_pol
