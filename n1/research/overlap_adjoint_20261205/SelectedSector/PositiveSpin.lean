import SelectedSector.Cartan
import SelectedSector.Rotations

/-! The physical left orbits of the positive highest blocks span the
positive closed subspace. This representation-theoretic input and the
one-shell convergence estimates replace interacting exactness. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}

def tested (b : Y →ₗ[ℂ] E) (Z : Submodule ℂ E) : Prop :=
  ∃ (H V U : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : FiniteDimensional ℂ H) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V)
    (_ : AddCommGroup U) (_ : Module ℂ U), ∃ D : Highest b Z H V U, Nonempty (Cartan D)

omit [FiniteDimensional ℂ E] in
theorem tested.image {Z : Submodule ℂ E} (h : tested b Z) : Z ≤ LinearMap.range b := by
  obtain ⟨H,V,U,_,_,_,_,_,_,_,D,⟨K⟩⟩ := h
  exact K.highest

structure LeftAction (b : Y →ₗ[ℂ] E) (q : E →ₗ[ℂ] V) (G : Type) where
  act : G → E →ₗ[ℂ] E
  zero : E →ₗ[ℂ] E
  fixed : ∀ g x, zero (act g x) = zero x
  closed : ∀ g x, q x = 0 → q (act g x) = 0
  rotations : Set (E →ₗ[ℂ] E)
  commute : ∀ u ∈ rotations, ∀ y, ∃ z, u (b y) = b z
  blocks : Set (Submodule ℂ E)
  checks : ∀ Z ∈ blocks, tested b Z
  span : LinearMap.ker q ⊓ LinearMap.ker zero ≤ Submodule.span ℂ
    {x | ∃ Z ∈ blocks, ∃ u ∈ rotations, ∃ y ∈ Z, u y = x}

variable (L : LeftAction b q G)

omit [FiniteDimensional ℂ E] [Fintype G] in
theorem LeftAction.positive (x : E) (hx : q x = 0) (hs : L.zero x = 0) : ∃ y, b y = x := by
  have he := L.span (show x ∈ LinearMap.ker q ⊓ LinearMap.ker L.zero from ⟨hx,hs⟩)
  apply (show Submodule.span ℂ _ ≤ LinearMap.range b from Submodule.span_le.mpr ?_) he
  rintro _ ⟨Z,hZ,u,hu,y,hy,rfl⟩
  obtain ⟨t,rfl⟩ := (L.checks Z hZ).image hy
  obtain ⟨z,hz⟩ := L.commute u hu t
  exact ⟨z,hz.symm⟩

def LeftAction.rotationsOf (K : ScalarShell b q neutral) (act : G → E →ₗ[ℂ] E)
    (weight : G → ℂ) (total : ∑ g, weight g = 1)
    (averaged : ∀ x, (∑ g, weight g • act g x) ∈ neutral) :
    Rotations b q neutral G :=
  ⟨K,act,weight,total,averaged,L.act,L.zero,L.fixed,L.closed,L.positive⟩

#print axioms XuGap.SelectedSector.tested
#print axioms XuGap.SelectedSector.tested.image
#print axioms XuGap.SelectedSector.LeftAction
#print axioms XuGap.SelectedSector.LeftAction.positive
#print axioms XuGap.SelectedSector.LeftAction.rotationsOf
end XuGap.SelectedSector
