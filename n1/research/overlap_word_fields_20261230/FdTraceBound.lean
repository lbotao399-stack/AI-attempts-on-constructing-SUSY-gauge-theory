import FdTraceClaim
import FdTraceCell

/-!
# Uniform lattice seminorm bounds for restrictions of spacetime test functions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {E : I → T.U.smooth} {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}

theorem continuous_grid_sup (s : Finset (ℕ × ℕ)) :
    Continuous (fun g : SchwartzMap (Fin 3 → ℝ) ℂ =>
      s.sup (schwartzSeminormFamily ℂ (Fin 3 → ℝ) ℂ) g) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact continuous_const
  | @insert i s a ih =>
    simp only [Finset.sup_insert,Seminorm.sup_apply]
    exact ((schwartz_withSeminorms ℂ (Fin 3 → ℝ) ℂ).continuous_seminorm i).sup ih

theorem restrict_bound : RestrictClaim := by
  intro j
  obtain ⟨C,P,p,b⟩ := grid_control j
  let q := (P.sup (schwartzSeminormFamily ℂ (Fin 3 → ℝ) ℂ)).comp planeRestrict.toLinearMap
  have i : Continuous q := (continuous_grid_sup P).comp planeRestrict.continuous
  obtain ⟨R,D,-,u⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ) q i
  refine ⟨C * D,R,mul_nonneg p D.2,fun f => ?_⟩
  obtain ⟨-,s,z,d⟩ := b (planeRestrict f)
  refine ⟨s,z,d.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (u f) p

theorem trace_estimate (s : SpatialBound E J) : FiniteBound E (traceKernel J) := by
  intro V
  obtain ⟨j,N,m,C,p,d⟩ := s V
  obtain ⟨D,P,q,b⟩ := restrict_bound j
  refine ⟨N,m,C * D,P,mul_nonneg p q,fun f x y => ?_⟩
  refine (d (planeRestrict f) x y).trans ?_
  rw [mul_assoc C D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b f).2.2 p) (norm_nonneg _)) (norm_nonneg _)

#print axioms FieldReconstruction.continuous_grid_sup
#print axioms FieldReconstruction.restrict_bound
#print axioms FieldReconstruction.trace_estimate
end FieldReconstruction
