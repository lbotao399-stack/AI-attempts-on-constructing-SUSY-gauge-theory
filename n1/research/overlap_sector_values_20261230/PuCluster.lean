import PuUnique
import PuEscape

/-!
# Clustering of translated polynomials is equivalent to a unique invariant line
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

theorem cluster_unique (s : Seed T) (a : Graded T) (q : Cluster T) :
    SpacetimeMixing.Unique T.U (T.Ω : T.H) := by
  apply fixed_from_lifts s a
  intro A p
  let c := ⟪(T.Ω : T.H),(A T.Ω : T.H)⟫_ℂ
  have y : SectorLimit.LiftFor T (proj T) A (c • (1 : T.H →L[ℂ] T.H)) := by
    apply (SectorLimit.detect s a _ (canonical T) _ p inferInstance ray escapes _).mpr
    intro B _ D _
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right]
    exact q A p escapes _ _
  exact ⟨c,(lift_vac s y).symm⟩

theorem scalar_cluster (s : Seed T) (a : Graded T) (n : ‖(T.Ω : T.H)‖ = 1)
    (q : Scalar T) : Cluster T := by
  intro A p ι F X e v w
  obtain ⟨Z,⟨l,u⟩,_⟩ := SectorLimit.spacelike s a _ (canonical T) A p
  have h := lift_vac s l
  obtain ⟨_,_,_,j,_⟩ := l
  obtain ⟨c,rfl⟩ := q Z j.1
  have k : ⟪(T.Ω : T.H),(A T.Ω : T.H)⟫_ℂ = c := by
    rw [← test_proj (T := T) (u := T.Ω) s.vacuum_trans,← h,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right,
      inner_self_eq_norm_sq_to_K,n]
    simp
  have t := u e v w
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right] at t
  rw [k]
  exact t

#print axioms SectorPurity.cluster_unique
#print axioms SectorPurity.scalar_cluster
end SectorPurity
