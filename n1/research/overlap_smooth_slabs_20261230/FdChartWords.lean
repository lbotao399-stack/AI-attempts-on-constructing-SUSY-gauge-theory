import FdChartClaim

/-!
# Reading a list of actual letters without changing its original order
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {A : Chart T M P}
variable {n : ℕ} {p : Fin n → P} {f g : Fin n → Test} {h : List L → ℂ}
variable {W : Set (Fin n → E4)} {w b : Word R}

theorem chart_right (a : Apart f) (k : R.admitted (chartList A p f)) :
    Right R (chartList A p f) := by
  refine ⟨k,fun u hu => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  rw [A.support]
  exact a.1 i

theorem chart_apart (d : DisjointWord A w) (e : w.val = chartList A p f) : Apart f := by
  have s := w.property.2
  have j := d.2
  rw [e] at s j
  have q (i : Fin n) : R.foot (A.letter (p i) (f i)) = tsupport (f i) := A.support _ _
  constructor
  · intro i
    have z := s _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [q i] at z
    exact z
  intro i k h
  rw [← q i,← q k]
  rcases lt_or_gt_of_ne h with h|h
  · exact List.pairwise_ofFn.mp j h
  exact (List.pairwise_ofFn.mp j h).symm

theorem chart_unpack (d : DisjointWord A w) :
    ∃ (n : ℕ) (p : Fin n → P) (f : Fin n → Test), w.val = chartList A p f ∧ Apart f := by
  let n := w.val.length
  have j (i : Fin n) : basic A (w.val.get i) := d.1 _ (List.get_mem _ _)
  unfold basic at j
  choose p f k e using j
  have t : w.val = chartList A p f := by
    have z : w.val.get = (fun i => A.letter (p i) (f i)) := funext e
    exact (List.ofFn_get w.val).symm.trans (congrArg List.ofFn z)
  exact ⟨n,p,f,t,chart_apart d t⟩

#print axioms FieldReconstruction.chart_right
#print axioms FieldReconstruction.chart_apart
#print axioms FieldReconstruction.chart_unpack
end FieldReconstruction
