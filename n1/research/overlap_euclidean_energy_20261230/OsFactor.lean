import OsSpaceClaim

/-!
# Bounded maps on a dense algebraic presentation extend through all null relations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem descend (q f : V →ₗ[ℂ] H)
    (z : ∀ u, q u = 0 → f u = 0) :
    ∃ B : LinearMap.range q →ₗ[ℂ] H, ∀ u, B (q.rangeRestrict u) = f u := by
  obtain ⟨A,h⟩ := q.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict q)
  refine ⟨f.comp A,?_⟩
  intro u
  have e : q (A (q.rangeRestrict u)) = q u :=
    congrArg Subtype.val (LinearMap.congr_fun h (q.rangeRestrict u))
  have k := z (A (q.rangeRestrict u) - u) (by rw [map_sub,e,sub_self])
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans k)

theorem extend [CompleteSpace H] (q f : V →ₗ[ℂ] H) (d : DenseRange q)
    (b : ∀ u, ‖f u‖ ≤ ‖q u‖) :
    ∃ B : H →L[ℂ] H, ‖B‖ ≤ 1 ∧ ∀ u, B (q u) = f u := by
  obtain ⟨A,r⟩ := descend q f (fun u e => norm_eq_zero.mp (le_antisymm
    ((b u).trans_eq (by rw [e,norm_zero])) (norm_nonneg _)))
  let M := LinearMap.range q
  have n (v : M) : ‖A v‖ ≤ 1 * ‖v‖ := by
    obtain ⟨u,rfl⟩ := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict q) v
    rw [one_mul,r]
    exact b u
  have m : DenseRange M.subtypeL := by
    intro z
    refine closure_mono ?_ (d z)
    rintro _ ⟨u,rfl⟩
    exact ⟨q.rangeRestrict u,rfl⟩
  have j : Isometry M.subtypeL := AddMonoidHomClass.isometry_of_norm _ (fun _ => rfl)
  let C := A.mkContinuous 1 n
  let B := C.extend M.subtypeL m j.isUniformInducing
  have e (u) : B (q u) = f u :=
    (C.extend_eq M.subtypeL m j.isUniformInducing (q.rangeRestrict u)).trans (r u)
  refine ⟨B,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,e⟩
  intro y
  rw [one_mul]
  exact d.induction_on (p := fun x => ‖B x‖ ≤ ‖x‖) y
    (isClosed_le (by fun_prop) (by fun_prop)) (fun u => by change ‖B (q u)‖ ≤ _;rw [e];exact b u)

#print axioms OsReflection.descend
#print axioms OsReflection.extend
end OsReflection
