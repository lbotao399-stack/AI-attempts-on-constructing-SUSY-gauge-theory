import AmCompressed
import AmPairNorm
import AmTestPair
import AmApproxIdentity
import AmEnd

/-!
# Abelianness of the bounded weak commutant before disintegration
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem on_vacuum (s : Seed T) (a : Graded T) (h : Single T B) (k : Single T C) :
    B (C T.Ω) = C (B T.Ω) := by
  apply total s
  intro D r
  obtain ⟨A,q,e⟩ := dual s r
  apply swap_vacuum s h k q r e.symm
  apply pass_pair s (fun _ p _ j f => pair_proj s a p j f)
    (fun _ p _ j f => norm_proj s a p j f) (pair_image s h)
  intro X p Y j f
  exact test_pair s a k q r e.symm p j f

theorem abelian : Abelian := by
  intro T s a B C h k
  exact separating s _ _ (product s h k) (product s k h) (on_vacuum s a h k)

#print axioms MixedVacuum.on_vacuum
#print axioms MixedVacuum.abelian
end MixedVacuum
