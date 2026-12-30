import OsSpinBase

/-!
# The rotation subgroup has compact matrix topology and continuous operations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem matrix_spin : Continuous (fun A : rotations => A.val.val) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem inverse_spin (A : rotations) : (A⁻¹ : rotations).val.val = star A.val.val := by
  have b : (A⁻¹ : rotations).val.val * A.val.val = 1 :=
    congrArg (fun B : rotations => B.val.val) (inv_mul_cancel A)
  have j : A.val.val * star A.val.val = 1 := A.property.2
  calc
    _ = (A⁻¹ : rotations).val.val * (A.val.val * star A.val.val) := by rw [j,mul_one]
    _ = star A.val.val := by rw [← mul_assoc,b,one_mul]

theorem spin_topological : IsTopologicalGroup rotations := by
  have m : Continuous (fun p : rotations × rotations => p.1 * p.2) := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    exact (matrix_spin.comp continuous_fst).mul (matrix_spin.comp continuous_snd)
  have i : Continuous (fun A : rotations => A⁻¹) := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun A : rotations => (A⁻¹ : rotations).val.val)
    simp only [inverse_spin]
    exact matrix_spin.star
  letI : ContinuousMul rotations := ⟨m⟩
  letI : ContinuousInv rotations := ⟨i⟩
  exact {}

theorem spin_compact : CompactSpace rotations := by
  let f := fun A : rotations => A.val.val
  have ef : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have e : Set.range f = {A : M2 | A.det = 1} ∩ {A : M2 | A ∈ unitary M2} := by
    ext A
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val.property,x.property⟩
    · rintro ⟨d,m⟩
      exact ⟨⟨⟨A,d⟩,m⟩,rfl⟩
  have cl : IsClosed (Set.range f) := by
    rw [e]
    refine (isClosed_eq (continuous_id.matrix_det) continuous_const).inter ?_
    change IsClosed ({A : M2 | star A * A = 1} ∩ {A : M2 | A * star A = 1})
    exact (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)
  have bd : IsCompact {A : M2 | ∀ i j, A i j ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_closedBall _ _))
  refine ⟨?_⟩
  rw [ef.isCompact_iff,image_univ]
  refine bd.of_isClosed_subset cl ?_
  rintro _ ⟨A,rfl⟩ i j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact entry_norm_bound_of_unitary A.property i j

#print axioms OsReflection.matrix_spin
#print axioms OsReflection.inverse_spin
#print axioms OsReflection.spin_topological
#print axioms OsReflection.spin_compact
end OsReflection
