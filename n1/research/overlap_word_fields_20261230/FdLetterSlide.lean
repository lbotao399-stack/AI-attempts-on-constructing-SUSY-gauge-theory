import FdLetterData
import OsRawPair

/-!
# A centered Euclidean insertion equals a Gram entry on retreated words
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

theorem near_mirror (b : Stable R) {W : List L} {s : ℝ≥0} (d : NearPlane R s W) :
    NearPlane R s (reflected R W) := by
  refine ⟨b.mirror _ d.1,?_⟩
  intro a k
  obtain ⟨z,i,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp k)
  obtain ⟨f,q⟩ := d.2 z i
  refine ⟨b.compact _ f,?_⟩
  intro y p
  obtain ⟨x,l,r⟩ := b.normal _ _ p
  rw [r,abs_neg]
  exact q _ l

theorem near_right (M : Motion R) {W : List L} {s : ℝ≥0} (d : NearPlane R s W) :
    Right R (OsReflection.translate M (time s) W) := by
  refine ⟨M.admits _ _ d.1,?_⟩
  intro a k
  obtain ⟨z,i,rfl⟩ := List.mem_map.mp k
  obtain ⟨f,q⟩ := d.2 z i
  rw [M.foot]
  refine ⟨f.image (continuous_const.add continuous_id),?_⟩
  rintro _ ⟨x,l,rfl⟩
  have p := (abs_lt.mp (q _ l)).1
  simp only [PiLp.add_apply,time,EuclideanSpace.single_apply,if_true]
  linarith

theorem slide_middle (a : ∀ x w, h (OsReflection.translate M x w) = h w)
    (s : ℝ≥0) (W : List L) (j i : Word R) :
    h (reflected R (OsReflection.translate M (time s) j.val) ++
      (W ++ OsReflection.translate M (time s) i.val)) =
    h (reflected R j.val ++ (OsReflection.translate M (time s) W ++
      OsReflection.translate M (time (s+s : ℝ≥0)) i.val)) := by
  have q := a (time s) (reflected R (OsReflection.translate M (time s) j.val) ++
    (W ++ OsReflection.translate M (time s) i.val))
  have d (x : E4) (u v : List L) : OsReflection.translate M x (u ++ v) =
      OsReflection.translate M x u ++ OsReflection.translate M x v := List.map_append
  rw [d,d,flip_later,add_shift,← time_add,add_neg_cancel,time_zero,zero_shift,
    add_shift,← time_add] at q
  rw [flip_later,NNReal.coe_add]
  exact q.symm

theorem centered_pair (b : Stable R) (a : ∀ x w, h (OsReflection.translate M x w) = h w)
    (s : ℝ≥0) (W : List L) (E : Word R)
    (p : E.val = OsReflection.translate M (time s) W) (j i : Word R) :
    sandwich R h W (later M s j) (later M s i) =
      OsReflection.kernel R h j (prepend M b E (s+s) i) := by
  simp only [sandwich,later,internal_shift,count_shift,OsReflection.kernel,prepend_val,
    count_append,p,slide_middle a s W j i]

#print axioms FieldReconstruction.near_mirror
#print axioms FieldReconstruction.near_right
#print axioms FieldReconstruction.slide_middle
#print axioms FieldReconstruction.centered_pair
end FieldReconstruction
