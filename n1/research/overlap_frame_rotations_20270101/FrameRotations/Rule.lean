import FrameRotations.Nodes

/-! One set of Euclidean nodes simultaneously averages all endomorphisms and gives exact covariance for the complex rotation group. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def blend (ρ : G →* Module.End ℂ V) (σ : G → Module.End ℂ W) (s : Finset K)
    (w : K → ℂ) (J : V →ₗ[ℂ] W) : V →ₗ[ℂ] W :=
  ∑ k ∈ s, w k • (σ k.1 ∘ₗ J ∘ₗ ρ k.1⁻¹)

theorem blend_apply (ρ : G →* Module.End ℂ V) (σ : G → Module.End ℂ W) (s : Finset K)
    (w : K → ℂ) (J : V →ₗ[ℂ] W) (v : V) :
    blend ρ σ s w J v = ∑ k ∈ s, w k • σ k.1 (J (ρ k.1⁻¹ v)) := by
  simp only [blend,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]

structure Rule (ρ : G →* Module.End ℂ V) (s : Finset K) (w : K → ℂ) : Prop where
  one : (∑ k ∈ s, w k) = 1
  average : ∀ (A : Module.End ℂ V) v (l : V →ₗ[ℂ] ℂ), l (blend ρ ρ s w A v) =
    m (fun g => l (ρ g (A (ρ g⁻¹ v))))

variable {ρ : G →* Module.End ℂ V} {s : Finset K} {w : K → ℂ}

theorem rule [FiniteDimensional ℂ V] (p : PolRep ρ) :
    ∃ s w, Rule ρ s w := by
  obtain ⟨s,w,a,h⟩ := quadrature _ (act_pol ρ p)
  refine ⟨s,w,a,fun A v l => ?_⟩
  rw [blend_apply,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact h ((l ∘ₗ LinearMap.applyₗ v) ∘ₗ LinearMap.applyₗ A)

theorem commute (p : PolRep ρ) (r : Rule ρ s w)
    (A : Module.End ℂ V) (g : G) (v : V) :
    blend ρ ρ s w A (ρ g v) = ρ g (blend ρ ρ s w A v) := by
  apply ext_dual
  intro l
  refine UnitaryMean.dense WardProof.UnitaryDense (p v (l ∘ₗ blend ρ ρ s w A))
    (p _ l) (fun h a b => ?_) g
  change l (blend ρ ρ s w A (ρ h v)) = (l ∘ₗ ρ h) (blend ρ ρ s w A v)
  rw [r.average,r.average,← m_left _ h a b]
  congr 1
  funext x
  have mul (k j : G) (u : V) : ρ (k * j) u = ρ k (ρ j u) := by rw [map_mul]; rfl
  change l (ρ (h*x) (A (ρ (h*x)⁻¹ (ρ h v)))) = l (ρ h (ρ x (A (ρ x⁻¹ v))))
  rw [← mul (h*x)⁻¹, mul_inv_rev, mul_assoc,inv_mul_cancel,mul_one,mul h x]

end FrameRotations

#print axioms FrameRotations.blend_apply
#print axioms FrameRotations.rule
#print axioms FrameRotations.commute
