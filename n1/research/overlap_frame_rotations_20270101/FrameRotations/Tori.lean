import FrameRotations.Graph
import FrameRotations.Generation

/-! Two fixed Euclidean rotations test any pair of finite polynomial actions. No uniform degree bound or a priori inverse estimate is used. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (J : ℕ → V ≃ₗ[ℂ] W)
  [FiniteDimensional ℂ V] {ρ : G →* Module.End ℂ V} {τ : G →* Module.End ℂ W}

theorem pair_pol (a : PolRep ρ) (b : PolRep τ)
    (L : (Module.End ℂ V × Module.End ℂ W) →ₗ[ℂ] ℂ) :
    Pol fun g => L (ρ g,τ g) := by
  let A := Module.End ℂ V
  let B := Module.End ℂ W
  have e (g : G) : L (ρ g,τ g) =
      L (LinearMap.inl ℂ A B (ρ g)) + L (LinearMap.inr ℂ A B (τ g)) := by
    rw [← map_add]
    simp
  simp only [e]
  exact (pol_hom a (L ∘ₗ LinearMap.inl ℂ A B)).add (pol_hom b (L ∘ₗ LinearMap.inr ℂ A B))

theorem torus (a : PolRep ρ) (b : PolRep τ) (t : Bool)
    (h : ∀ i : ℕ, leg t (phase ^ (8*i)) ∈ passes J ρ τ) (z : ℂˣ) :
    leg t z ∈ passes J ρ τ := by
  let S := graph J
  change (ρ (leg t z),τ (leg t z)) ∈ S
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply ext_dual
  intro l
  rw [map_zero]
  refine (restriction t (pair_pol a b (l ∘ₗ S.mkQ))).vanish _ phase_injective ?_ z
  intro i
  let g := leg t (phase ^ (8*i))
  change l (Submodule.Quotient.mk (p := S) (ρ g,τ g)) = 0
  have e : (ρ g,τ g) ∈ S := h i
  rw [(Submodule.Quotient.mk_eq_zero S).mpr e,map_zero]

theorem two_columns (a : PolRep ρ) (b : PolRep τ)
    (h : Columns (transported J (ρ first.1)) (τ first.1))
    (k : Columns (transported J (ρ second.1)) (τ second.1)) (g : G) :
    Columns (transported J (ρ g)) (τ g) :=
  show g ∈ passes J ρ τ from two h k (torus J a b) g

end FrameRotations

#print axioms FrameRotations.pair_pol
#print axioms FrameRotations.torus
#print axioms FrameRotations.two_columns
