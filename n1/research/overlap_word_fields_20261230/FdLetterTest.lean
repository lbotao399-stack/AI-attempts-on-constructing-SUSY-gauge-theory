import FdLetterMove
import FdLetterAdjoint
import FdContactSeq
import EbYBack

/-!
# The support condition places every finite collection inside a common admissible slab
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

theorem probes_star (b : Stable R)
    (a : ∀ x w, h (OsReflection.translate M x w) = h w)
    (k : ∀ j i, conj (OsReflection.kernel R h i j) = OsReflection.kernel R h j i)
    {D : Probes T L} (t : Shrinking R D) (f : ProbeFlip R D) :
    ContactStar (wordProbes R h D) := by
  intro V g z d w i j
  obtain ⟨r,v,u,rfl,rfl⟩ := simultaneous_retreat
    (retreat_words M (later M) (fun _ _ => rfl)) j i
  apply eventual_contact
  filter_upwards [f V g z d w,t V g d (SlabTransfer.step r) (step_pos r)] with n l q
  obtain ⟨π,p⟩ := l
  unfold wordProbes
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(p m).1,(p m).2]
  exact weighted_adjoint b a k (q m) (D.coeff n V g m) v u

theorem letter_tests : LetterTests := by
  intro T L R M h P b a k p D d e f
  exact ⟨probes_star b a k d e,probes_move a p f⟩

#print axioms FieldReconstruction.probes_star
#print axioms FieldReconstruction.letter_tests
end FieldReconstruction
