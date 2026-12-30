import FdLetterData
import OsEntries

/-!
# Spatial covariance follows from translated probe words and the one hierarchy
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

theorem sandwich_spatial (a : ∀ x w, h (OsReflection.translate M x w) = h w)
    {P : tangent → Word R → Word R} (p : ∀ x w, (P x w).val = OsReflection.translate M x w.val)
    (x : tangent) (W : List L) (j i : Word R) :
    sandwich R h (OsReflection.translate M x W) (P x j) (P x i) = sandwich R h W j i := by
  have q := a x (reflected R j.val ++ (W ++ i.val))
  have d (u v : List L) : OsReflection.translate M x (u ++ v) =
      OsReflection.translate M x u ++ OsReflection.translate M x v := List.map_append
  rw [d,d] at q
  simp only [sandwich,p,internal_shift,count_shift,flip_along,q]

theorem eventual_contact {x y : ℕ → ℂ} (p : ∀ᶠ n : ℕ in atTop, x n = y n) :
    ContactError x y := by
  refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
  filter_upwards [p] with n q
  exact (sub_eq_zero.mpr q).symm

theorem probes_move (a : ∀ x w, h (OsReflection.translate M x w) = h w)
    {P : tangent → Word R → Word R} (p : ∀ x w, (P x w).val = OsReflection.translate M x w.val)
    {D : Probes T L} (z : ProbeShift M D) : ContactMove P (wordProbes R h D) := by
  intro x V g f d e i j
  apply eventual_contact
  filter_upwards [z x V g f d e] with n k
  obtain ⟨π,u⟩ := k
  unfold wordProbes
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(u r).1,(u r).2]
  exact congrArg (D.coeff n V g r * ·) (sandwich_spatial a p (gridShift x) (D.letters n V g r) j i)

#print axioms FieldReconstruction.sandwich_spatial
#print axioms FieldReconstruction.eventual_contact
#print axioms FieldReconstruction.probes_move
end FieldReconstruction
