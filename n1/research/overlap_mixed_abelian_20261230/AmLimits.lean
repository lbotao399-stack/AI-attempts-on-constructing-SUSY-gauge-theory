import AmWeak
import AmAxis
import AmLocality
import AmAt

/-!
# Weak limits of translated forms with a fixed smooth input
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

theorem right_limit {u : T.U.smooth} (hu : Fixed T u) (X : Module.End ℂ T.U.smooth)
    (w : T.H) :
    Tendsto (fun t => ⟪w,(atPoint T (ray t) X u : T.H)⟫_ℂ)
      atTop (𝓝 ⟪w,(proj T (X u) : T.H)⟫_ℂ) := by
  simp_rw [at_fixed hu]
  exact move_limit T _ _ ray_norm

theorem left_limit {u : T.U.smooth} (hu : Fixed T u) (X : Module.End ℂ T.U.smooth)
    (w : T.H) :
    Tendsto (fun t => ⟪(atPoint T (ray t) X u : T.H),w⟫_ℂ)
      atTop (𝓝 ⟪(proj T (X u) : T.H),w⟫_ℂ) := by
  simpa using (right_limit hu X w).star

theorem mixing : ConditionalMixing := by
  intro T v
  refine ⟨proj T v,fixed_proj v,fun u hu => test_proj hu v,?_⟩
  intro ι F X h w
  exact move_limit T v w h

#print axioms MixedVacuum.right_limit
#print axioms MixedVacuum.left_limit
#print axioms MixedVacuum.mixing
end MixedVacuum
