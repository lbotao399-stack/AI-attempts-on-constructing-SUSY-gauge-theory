import OsFactor

/-!
# Adjoint identities force descent and permit a common invariant word domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : V →ₗ[ℂ] H}

theorem dense_zero (d : DenseRange q) {z : H} (h : ∀ v, ⟪q v,z⟫_ℂ = 0) : z = 0 :=
  (inner_self_eq_zero (𝕜 := ℂ)).mp
    (d.induction_on (p := fun x => ⟪x,z⟫_ℂ = 0) z
      (isClosed_eq (by fun_prop) continuous_const) h)

theorem restrict (q : V →ₗ[ℂ] H) (F : Module.End ℂ V)
    (h : ∀ u, q u = 0 → q (F u) = 0) :
    ∃ O : Module.End ℂ (LinearMap.range q),
      ∀ u, O (q.rangeRestrict u) = q.rangeRestrict (F u) := by
  obtain ⟨A,k⟩ := descend q (q.comp F) h
  have e (x : LinearMap.range q) : A x ∈ LinearMap.range q := by
    obtain ⟨u,rfl⟩ := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict q) x
    exact ⟨F u,(k u).symm⟩
  exact ⟨A.codRestrict _ e,fun u => Subtype.ext (k u)⟩

theorem descend_pair (d : DenseRange q) (F G : Module.End ℂ V) (c : ℂ)
    (a : conj c * c = 1) (k : ∀ v u, ⟪q v,q (F u)⟫_ℂ = ⟪c • q (G v),q u⟫_ℂ) :
    ∃ O B : Module.End ℂ (LinearMap.range q),
      (∀ u, O (q.rangeRestrict u) = q.rangeRestrict (F u)) ∧
      (∀ v, B (q.rangeRestrict v) = q.rangeRestrict (G v)) ∧
      ∀ x y : LinearMap.range q, ⟪(y : H),(O x : H)⟫_ℂ = ⟪c • (B y : H),(x : H)⟫_ℂ := by
  have m (u) (z : q u = 0) : q (F u) = 0 := by
    apply dense_zero d
    intro v
    rw [k,z,inner_zero_right]
  have n (v) (z : q v = 0) : q (G v) = 0 := by
    apply dense_zero d
    intro u
    have t := k v u
    rw [z,inner_zero_left,inner_smul_left] at t
    have r : conj c ≠ 0 := left_ne_zero_of_mul_eq_one a
    have w : ⟪q (G v),q u⟫_ℂ = 0 := (mul_eq_zero.mp t.symm).resolve_left r
    rw [← inner_conj_symm,w,map_zero]
  obtain ⟨O,l⟩ := restrict q F m
  obtain ⟨B,r⟩ := restrict q G n
  refine ⟨O,B,l,r,?_⟩
  intro x y
  obtain ⟨u,rfl⟩ := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict q) x
  obtain ⟨v,rfl⟩ := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict q) y
  rw [l,r]
  exact k v u

#print axioms OsReflection.dense_zero
#print axioms OsReflection.restrict
#print axioms OsReflection.descend_pair
end OsReflection
