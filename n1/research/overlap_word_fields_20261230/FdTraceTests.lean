import FdTraceClaim

/-!
# Spatial word identities give the three hyperplane tests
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

theorem trace_compact {f : Test} (h : HasCompactSupport f) : HasCompactSupport (planeRestrict f) := by
  have a : Function.Injective planeEmbed.toLinearMap := by
    intro x y k
    change planeEmbed x = planeEmbed y at k
    funext i
    rw [← embed_succ x i,← embed_succ y i,k]
  exact h.comp_isClosedEmbedding (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr a))

theorem trace_zero (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) : PlaneTrace (traceKernel J) := by
  intro V f g h
  change J V (planeRestrict f) = J V (planeRestrict g)
  congr 1
  ext y
  exact h _ (embed_zero y)

theorem trace_star (a : SpatialStar J) : PlaneStar (traceKernel J) := by
  intro V f k
  exact a V (planeRestrict f) (planeRestrict (Deriv.cj f)) (trace_compact k)
    (fun x => Deriv.cj_apply f (planeEmbed x))

theorem trace_spatial (x : E4) (p : x 0 = 0) : ∃ y, planeEmbed y = x := by
  refine ⟨fun i => x i.succ,?_⟩
  ext i
  cases i using Fin.cases with
  | zero => exact (embed_zero _).trans p.symm
  | succ i => exact embed_succ _ i

theorem trace_move (m : SpatialMove E J) : PlaneMove E (traceKernel J) := by
  intro x p
  obtain ⟨y,rfl⟩ := trace_spatial x p
  obtain ⟨a,h,u⟩ := m y
  refine ⟨a,h,fun V f k => u V (planeRestrict f)
    (planeRestrict (Deriv.tr (planeEmbed y) f)) (trace_compact k) ?_⟩
  intro z
  rw [plane_apply,plane_apply,Deriv.tr,SchwartzMap.compSubConstCLM_apply,map_add,add_sub_cancel_right]

#print axioms FieldReconstruction.trace_compact
#print axioms FieldReconstruction.trace_zero
#print axioms FieldReconstruction.trace_star
#print axioms FieldReconstruction.trace_spatial
#print axioms FieldReconstruction.trace_move
end FieldReconstruction
