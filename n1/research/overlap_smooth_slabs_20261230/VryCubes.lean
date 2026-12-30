import VryConverse

/-!
# The bounds for separate cubes add without any common reflection grid
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
open SlabCoefficients SlabDensity SlabTrace InsertionEstimate
namespace MovingSlabs
variable {T : Theory}

theorem cubes : CubesClaim := by
  intro T I ι _ E G g a R L b p
  have h (i) := (converse g _ _).mp (b i)
  refine (converse g _ _).mpr ⟨?_,(Finset.sum_nonneg (fun i _ => (h i).2.1)).trans p,?_⟩
  · intro i j
    rw [← gram g,← gram g]
    simp only [together,LinearMap.sum_apply,map_sum,sum_inner,inner_sum]
    exact Finset.sum_congr rfl fun k _ => SlabFields.adjoint_span (gram g) (h k).1 _ _
  intro x
  change ‖q E ((together a).A x)‖ ≤ L * ‖q E x‖
  simp only [together,LinearMap.sum_apply,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, R i * ‖q E x‖ := Finset.sum_le_sum fun i _ => (h i).2.2 x
    _ ≤ _ := by rw [← Finset.sum_mul];exact mul_le_mul_of_nonneg_right p (norm_nonneg _)

#print axioms MovingSlabs.cubes
end MovingSlabs
