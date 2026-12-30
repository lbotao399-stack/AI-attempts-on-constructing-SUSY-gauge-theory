import VcSquare
import VcSup
import VcProd

/-!
# A positive form estimate without a square root approximation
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

theorem step (s : Seed T) (k : Corner T z)
    (p : A ∈ localPoly T) (r : D ∈ localPoly T) (e : IsAdj A D) :
    ‖(A (act k T.Ω) : T.H)‖ * ‖(A (act k T.Ω) : T.H)‖ ≤
      ‖(A T.Ω : T.H)‖ * ‖(A (act (compose (dagger k) k) T.Ω) : T.H)‖ := by
  let l := compose (dagger k) k
  rw [quadratic s k p r e,← ContinuousLinearMap.adjoint_inner_right]
  change ‖⟪(T.Ω : T.H),z.adjoint.comp z ((D * A) T.Ω)⟫_ℂ‖ ≤ _
  have h : Fixed T T.Ω := s.vacuum_trans
  rw [before s l (mul_poly r p),test_proj h]
  change ‖⟪(T.Ω : T.H),(D (A (act l T.Ω)) : T.H)⟫_ℂ‖ ≤ _
  rw [e.symm]
  exact norm_inner_le_norm _ _

theorem contraction (s : Seed T) (k : Corner T z) (c : ‖z‖ ≤ 1) (p : A ∈ localPoly T) :
    ‖(A (act k T.Ω) : T.H)‖ ≤ ‖(A T.Ω : T.H)‖ := by
  obtain ⟨D,r,e⟩ := dual s p
  let I := {B : T.H →L[ℂ] T.H // Corner T B ∧ ‖B‖ ≤ 1}
  let f : I → ℝ := fun B => ‖(A (act B.property.1 T.Ω) : T.H)‖
  have l (B : I) : ‖B.val.adjoint.comp B.val‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_one₀ B.property.2 (norm_nonneg _) B.property.2
  let m : I → I := fun B => ⟨_,compose (dagger B.property.1) B.property.1,l B⟩
  exact bound_by_iteration f ‖(A T.Ω : T.H)‖
    (1 + ‖(T.Ω : T.H)‖ * ‖((D * A) T.Ω : T.H)‖) ⟨z,k,c⟩ m
    (fun _ => norm_nonneg _) (norm_nonneg _)
    (fun B => uniform s B.property.1 B.property.2 p r e)
    (fun B => step s B.property.1 p r e)

#print axioms VacuumCorner.step
#print axioms VacuumCorner.contraction
end VacuumCorner
