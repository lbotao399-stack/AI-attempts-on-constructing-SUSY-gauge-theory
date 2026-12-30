import VcStatements
import VcProjection

/-!
# Restriction of a weakly commuting bounded operator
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

def restrict (T : Theory) (B : T.H →L[ℂ] T.H) := B.comp (project T)

theorem restricted (s : Seed T) (p : Single T B) : Corner T (restrict T B) := by
  refine ⟨fun v => sent s p (fixed_proj v),?_,?_⟩
  · intro v
    have e : (restrict T B).adjoint v = (proj T (B.adjoint v) : T.H) := by
      apply ext_inner_left ℂ
      intro w
      rw [ContinuousLinearMap.adjoint_inner_right,proj_adj,
        ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [e]
    exact fixed_proj _
  · intro A q D _ d v w hv hw
    obtain ⟨u,e,h⟩ := strong s p v
    change ⟪(w : T.H),B (proj T (A v))⟫_ℂ = ⟪(D w : T.H),B (proj T v)⟫_ℂ
    rw [move_proj s p,test_proj hw,self hv,h A q,d,e]

theorem restrict_norm (T : Theory) (B : T.H →L[ℂ] T.H) : ‖restrict T B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact (B.le_opNorm (proj T v)).trans
    (mul_le_mul_of_nonneg_left (proj_norm v) (norm_nonneg _))

#print axioms VacuumCorner.restrict
#print axioms VacuumCorner.restricted
#print axioms VacuumCorner.restrict_norm
end VacuumCorner
