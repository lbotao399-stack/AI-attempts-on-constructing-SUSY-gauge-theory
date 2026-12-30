import GsClaim

/-!
# A star automorphism of the continuous functions acts by a unique homeomorphism
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

open WeakDual
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

def onPoints (β : C(X,ℂ) ≃⋆ₐ[ℂ] C(X,ℂ)) : C(X,X) :=
  let e := CharacterSpace.homeoEval X ℂ
  (e.symm : C(_, _)).comp ((CharacterSpace.compContinuousMap
    (β : C(X,ℂ) →⋆ₐ[ℂ] C(X,ℂ))).comp (e : C(_, _)))

theorem point_read (β : C(X,ℂ) ≃⋆ₐ[ℂ] C(X,ℂ)) (f : C(X,ℂ)) (x : X) :
    f (onPoints β x) = β f x := by
  let e := CharacterSpace.homeoEval X ℂ
  let c := CharacterSpace.compContinuousMap (β : C(X,ℂ) →⋆ₐ[ℂ] C(X,ℂ))
  change e (e.symm (c (e x))) f = _
  rw [e.apply_symm_apply]
  rfl

theorem point_unique {x y : X} (h : ∀ f : C(X,ℂ), f x = f y) : x = y :=
  (CharacterSpace.homeoEval X ℂ).injective (CharacterSpace.ext h)

def onSpace (β : C(X,ℂ) ≃⋆ₐ[ℂ] C(X,ℂ)) : X ≃ₜ X where
  toFun := onPoints β
  invFun := onPoints β.symm
  left_inv x := by
    apply point_unique
    intro f
    rw [point_read,point_read,β.apply_symm_apply]
  right_inv x := by
    apply point_unique
    intro f
    rw [point_read,point_read,β.symm_apply_apply]
  continuous_toFun := (onPoints β).continuous
  continuous_invFun := (onPoints β.symm).continuous

#print axioms SectorSpectrum.onPoints
#print axioms SectorSpectrum.point_read
#print axioms SectorSpectrum.point_unique
#print axioms SectorSpectrum.onSpace
end SectorSpectrum
