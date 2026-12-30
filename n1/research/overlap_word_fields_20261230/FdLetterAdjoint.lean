import FdLetterSlide

/-!
# The reflected word carries exactly the internal reversal factor
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection
namespace FieldReconstruction
variable {T : Theory} {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ}

theorem mirror_translate (M : Motion R) (s : ℝ≥0) (W : List L) :
    OsReflection.translate M (time s) (reflected R W) =
      reflected R (OsReflection.translate M (time (-(s+s : ℝ≥0) : ℝ))
        (OsReflection.translate M (time s) W)) := by
  rw [add_shift,← time_add,flip_later,NNReal.coe_add]
  have k : -(-((s : ℝ) + s) + s) = (s : ℝ) := by ring
  rw [k]

theorem sandwich_adjoint (b : Stable R)
    (a : ∀ x w, h (OsReflection.translate M x w) = h w)
    (k : ∀ j i, conj (OsReflection.kernel R h i j) = OsReflection.kernel R h j i)
    {s : ℝ≥0} {W : List L} (d : NearPlane R s W) (j i : Word R) :
    conj (sandwich R h (reflected R W) (later M s i) (later M s j)) =
      internal R W * sandwich R h W (later M s j) (later M s i) := by
  let E : Word R := ⟨_,near_right M d⟩
  let F : Word R := ⟨_,near_right M (near_mirror b d)⟩
  rw [centered_pair b a s W E rfl j i,centered_pair b a s (reflected R W) F rfl i j,k]
  have q := adjoint_pair M b a E F (s+s) (mirror_translate M s W) j i
  have z : internal R E.val = internal R W := internal_shift M (time s) W
  rwa [z] at q

theorem weighted_adjoint (b : Stable R)
    (a : ∀ x w, h (OsReflection.translate M x w) = h w)
    (k : ∀ j i, conj (OsReflection.kernel R h i j) = OsReflection.kernel R h j i)
    {s : ℝ≥0} {W : List L} (d : NearPlane R s W) (c : ℂ) (j i : Word R) :
    c * sandwich R h W (later M s j) (later M s i) =
      conj (conj c * internal R W *
        sandwich R h (reflected R W) (later M s i) (later M s j)) := by
  rw [map_mul,map_mul,starRingEnd_self_apply,sandwich_adjoint b a k d,
    mul_assoc c,← mul_assoc (conj (internal R W)),internal_norm,one_mul]

#print axioms FieldReconstruction.mirror_translate
#print axioms FieldReconstruction.sandwich_adjoint
#print axioms FieldReconstruction.weighted_adjoint
end FieldReconstruction
