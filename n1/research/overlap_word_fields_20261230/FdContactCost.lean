import FdContactClaim
import EbCEnd

/-!
# Turn slab coefficient bounds into the dyadic estimate with the spatial lattice seminorm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection SlabCoefficients
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {Q : Contacts T I} {J : SpatialKernel T I} {P : tangent → I → I}
variable {G : I → I → ℂ} {C : ℝ≥0 → I → I}

theorem coefficient_size {E : I → T.U.smooth} (k : SlabCoefficients.Gram E G) (x : I →₀ ℂ) :
    SlabTransfer.size E x = gramSize G x := by
  rw [gramSize,← SlabCoefficients.gram k,inner_self_eq_norm_sq_to_K]
  change ‖SlabCoefficients.q E x‖ = Real.sqrt (((‖SlabCoefficients.q E x‖ : ℂ)^2).re)
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)]

theorem coefficient_grid : CoefficientGridClaim := by
  intro T B I G C E J a p h
  have b : GridThermal C E J := by
    intro V
    obtain ⟨j,N,D,d,z⟩ := h V
    refine ⟨j,N,D,d,fun g n x y => ?_⟩
    rw [← SlabCoefficients.shift_form]
    exact SlabCoefficients.limit B C E G _ _ a p (z g n) x y
  refine ⟨?_,b⟩
  intro V
  obtain ⟨j,N,D,d,z⟩ := b V
  refine ⟨j,N,D,d,fun g n x y => ?_⟩
  rw [← coefficient_size p,← coefficient_size p]
  exact z g n x y

#print axioms FieldReconstruction.coefficient_size
#print axioms FieldReconstruction.coefficient_grid
end FieldReconstruction
