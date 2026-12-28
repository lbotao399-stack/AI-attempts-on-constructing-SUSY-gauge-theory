import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Order.Zorn

/-!
# Orthogonal cyclic generators for a unital star representation

A maximal set of mutually orthogonal cyclic subspaces is total because
the represented algebra is closed under taking adjoints.
-/
noncomputable section
open Set Topology Filter
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace X]

theorem Compose.maximal_pairwise {A : Type*} (r : A → A → Prop) :
    ∃ s : Set A, Maximal (fun t : Set A => t.Pairwise r) s := by
  refine zorn_subset {t : Set A | t.Pairwise r} ?_
  intro c hc chain
  exact ⟨⋃₀ c,(Set.pairwise_sUnion chain.directedOn).mpr fun t ht => hc ht,
    fun t ht => Set.subset_sUnion_of_mem ht⟩

open Compose
variable (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

def Compose.cyclicOrth (x y : H) :=
  ∀ f g : C(X,ℂ), ⟪ρ f x,ρ g y⟫_ℂ = 0

theorem Compose.cyclic_symm : Symmetric (cyclicOrth ρ) := by
  intro x y h f g
  rw [← inner_conj_symm,h g f,map_zero]

theorem Compose.cyclic_perp (x y : H) (h : ∀ f : C(X,ℂ), ⟪ρ f x,y⟫_ℂ = 0) :
    cyclicOrth ρ x y := by
  intro f g
  have eq := h (star g * f)
  rw [map_mul,map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_left] at eq
  exact eq

theorem Compose.cyclic_total :
    ∃ s : Set H, (∀ i j : s, i ≠ j → cyclicOrth ρ i j) ∧
      ∀ y : H, (∀ (i : s) (f : C(X,ℂ)), ⟪ρ f i,y⟫_ℂ = 0) → y = 0 := by
  obtain ⟨s,hs⟩ := maximal_pairwise (cyclicOrth ρ)
  refine ⟨s,fun i j h => hs.1 i.property j.property (fun e => h (Subtype.ext e)),?_⟩
  intro y hy
  have he : (insert y s).Pairwise (cyclicOrth ρ) :=
    (Set.pairwise_insert_of_symmetric (cyclic_symm ρ)).mpr ⟨hs.1,fun x hx _ =>
      cyclic_symm ρ (cyclic_perp ρ x y (hy ⟨x,hx⟩))⟩
  have mem : y ∈ s := hs.2 he (Set.subset_insert _ _) (Set.mem_insert y s)
  have zero := hy ⟨y,mem⟩ 1
  rw [map_one,ContinuousLinearMap.one_apply] at zero
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp zero

#print axioms XuGap.Compose.maximal_pairwise
#print axioms XuGap.Compose.cyclic_symm
#print axioms XuGap.Compose.cyclic_perp
#print axioms XuGap.Compose.cyclic_total
end XuGap
