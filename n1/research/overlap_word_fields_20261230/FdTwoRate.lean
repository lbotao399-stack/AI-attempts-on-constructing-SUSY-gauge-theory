import FdTwoClaim
import EbTEnd
import EbPEnd
import FdTraceCell

/-!
# The two thermal operators force convergence of all finite difference densities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection SlabCoefficients SlabDensity
namespace FieldReconstruction
variable {T : Theory}

theorem two_limit : RateLimitClaim := by
  intro T B I C E G d t r g A D n k j₀ p u
  obtain ⟨a,b,h,y,z,v,j,w⟩ := u
  obtain ⟨F,⟨f,_⟩,_⟩ := SlabTrace.action E G d g a _ y
  obtain ⟨L,⟨l,_⟩,_⟩ := SlabTrace.action E G d g b _ z
  let R := D * (width n : ℝ)⁻¹ ^ (k+j₀+1)
  let S := D * (width n : ℝ)⁻¹ ^ k
  refine ⟨fun _ => (j₀+3)+2,fun m => terms a b (width n) (h m) R S (j₀+3),
    fun _ => factor k (j₀+3) * D * (scale n ^ (k+(j₀+3)))⁻¹,
    fun m => SlabDensity.valid y z (width_pos n) (v m) _,
    fun m => total_cost a b (h m) p n k j₀,tendsto_const_nhds,fun i o => ?_⟩
  simp only [SlabDensity.same]
  have q := SlabTrace.density_limit B C E G t r g a b F L f l _
    (width_pos n) h v j (j₀+3) i o
  exact ⟨q.cauchySeq,w i o⟩

theorem probe_bound : ProbeBoundClaim := by
  intro T B I C E G d t r g Q u V
  obtain ⟨j,k,l,D,p,v⟩ := u V
  obtain ⟨_,_,-,h⟩ := grid_control j
  refine ⟨j,k+(l+3),factor k (l+3) * D,mul_nonneg (factor_pos _ _) p,fun f n => ?_⟩
  rw [mul_assoc (factor k (l+3)) D]
  exact two_limit B C E G d t r g _ _ n k l (mul_nonneg p (h f).2.2.1) (v f n)

#print axioms FieldReconstruction.two_limit
#print axioms FieldReconstruction.probe_bound
end FieldReconstruction
