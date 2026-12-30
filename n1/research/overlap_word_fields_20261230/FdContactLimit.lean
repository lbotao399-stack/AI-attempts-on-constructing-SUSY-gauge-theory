import FdContactClaim
import FdContactSeq

/-!
# Asymptotic scalar identities suffice for an exact spatial insertion kernel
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

theorem contact_kernel (r : Retreat C) (b : ContactBound G C Q) (p : ContactLinear Q) :
    ∃ J : SpatialKernel T I, ContactReads Q J := by
  choose z h using contact_values r b
  refine ⟨LinearMap.mk₂ ℂ z ?_ ?_ ?_ ?_,h⟩
  · intro V W g
    funext j i
    exact contact_eq (p V W g g 1 j i).1 (h _ _ _ _) ((h V g j i).add (h W g j i))
  · intro c V g
    funext j i
    exact contact_eq (p V V g g c j i).2.1 (h _ _ _ _) ((h V g j i).const_mul c)
  · intro V g f
    funext j i
    exact contact_eq (p V V g f 1 j i).2.2.1 (h _ _ _ _) ((h V g j i).add (h V f j i))
  · intro c V g
    funext j i
    exact contact_eq (p V V g g c j i).2.2.2 (h _ _ _ _) ((h V g j i).const_mul c)

theorem contact_unique {K : SpatialKernel T I} (h : ContactReads Q J)
    (l : ContactReads Q K) : J = K := by
  refine LinearMap.ext fun V => LinearMap.ext fun g => ?_
  funext j i
  exact tendsto_nhds_unique (h V g j i) (l V g j i)

theorem contact_star (h : ContactReads Q J) (p : ContactStar Q) : SpatialStar J := by
  intro V g f k u i j
  exact contact_eq (p V g f k u i j) (h V g j i)
    ((Complex.continuous_conj.tendsto _).comp (h (T.star V) f i j))

theorem contact_transport (h : ContactReads Q J) (p : ContactMove P Q) :
    GridTransport P J := by
  intro x V g f k u i j
  exact contact_eq (p x V g f k u i j) (h V f _ _) (h V g j i)

theorem contact_limit : ContactLimitClaim := by
  intro T I G C P Q r b p s a
  obtain ⟨J,h⟩ := contact_kernel r b p
  exact ⟨J,⟨h,contact_coefficients b h,contact_star h s,contact_transport h a⟩,
    fun _ y => contact_unique y.1 h⟩

#print axioms FieldReconstruction.contact_kernel
#print axioms FieldReconstruction.contact_unique
#print axioms FieldReconstruction.contact_star
#print axioms FieldReconstruction.contact_transport
#print axioms FieldReconstruction.contact_limit
end FieldReconstruction
