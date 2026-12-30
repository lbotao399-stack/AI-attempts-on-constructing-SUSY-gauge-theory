import VrySeq
import VryCubes
import FdTwoRate

/-!
# Uniform chessboard budgets with no convergence assumption on the differences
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

theorem controlled : ChangeClaim := by
  intro T B I C E G _ t r g Q u V
  obtain ⟨j,k,o,D,p,v⟩ := u V
  obtain ⟨_,_,-,h₀⟩ := grid_control j
  refine ⟨j,k+(o+3),factor k (o+3) * D,mul_nonneg (factor_pos _ _) p,fun f n => ?_⟩
  rw [mul_assoc (factor k (o+3)) D]
  obtain ⟨a,b,h,y,z,l,e,d,j',w⟩ := v f n
  let R := D * gridMass j f * (width n : ℝ)⁻¹ ^ (k+o+1)
  let S := D * gridMass j f * (width n : ℝ)⁻¹ ^ k
  refine ⟨fun _ => (o+3)+2,fun m => terms (a m) (b m) (width n) (h m) R S (o+3),
    fun _ => factor k (o+3) * (D * gridMass j f) * (scale n ^ (k+(o+3)))⁻¹,
    fun m => SlabDensity.valid (y m) (z m) (width_pos n) (d m) _,
    fun m => total_cost (a m) (b m) (h m) (mul_nonneg p (h₀ f).2.2.1) n k o,
    tendsto_const_nhds,fun i o' => ?_⟩
  simp only [SlabDensity.same]
  exact ⟨density_seq g t r y l z e (width_pos n) d j' (o+3) i o',w i o'⟩

#print axioms MovingSlabs.controlled
end MovingSlabs
