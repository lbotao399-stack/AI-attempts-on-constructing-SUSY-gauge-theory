import VcStar
import VcZimage
import VcReconstruction

/-!
# On the invariant subspace the extension agrees with the original operator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}

variable {z y B C : T.H →L[ℂ] T.H}
variable {A D X Y : Module.End ℂ T.U.smooth}

theorem recovery (s : Seed T) (k : Corner T z) (h : Single T B)
    (m : ∀ A ∈ localPoly T, B (A T.Ω : T.H) = (A (act k T.Ω) : T.H)) :
    Lifts T z B := by
  have g : restrict T B = z := by
    apply ContinuousLinearMap.ext
    have u : (fun v => restrict T B v) = fun v => z v := by
      apply maps s (restrict T B).continuous z.continuous
      intro X p
      change B (proj T (X T.Ω)) = z (X T.Ω)
      rw [move_proj s h, m X p, before s k p]
    exact congrFun u
  refine ⟨h,?_⟩
  intro v hv
  exact (congrArg B (self hv).symm).trans (DFunLike.congr_fun g v)

#print axioms VacuumCorner.recovery
end VacuumCorner
