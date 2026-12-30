import PhysicalSector.SectorKernel
import LatticeDag.Split.Ring.FreeModel
import MassLift.Seven

/-! Separate the interacting field equations leaf from the purely free
dimension comparison. The only label identification used here is the
linear equivalence already in ShortDistanceFrame. -/
noncomputable section
open GoT LatticeGap LatticeDag LatticeDag.FieldNodes Module
open LatticeDag.RingSplit.FreeModel (freeM)
namespace PhysicalSector

variable {P : Programme} {E : Euclid P} {S : Schwinger} {G : Points}
    {o : Ops} {M : Mixture}

theorem frame_rank (b : Built S G o M) (F : RingSplit.Frame freeM M.T) (n : ℕ) :
    freeM.d n + finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n) =
      finrank ℂ (Label.dim n) := by
  haveI := labelDim_finite n
  have h := LinearMap.finrank_range_add_finrank_ker (M.read ∘ₗ (Label.dim n).subtype)
  rw [LinearMap.ker_comp, finrank_comap_subtype, LinearMap.range_comp,
    Submodule.range_subtype, ← b.dim, (F.J n 0).finrank_eq] at h
  simpa only [RingSplit.Free.X, finrank_euclideanSpace_fin] using h

theorem frame_equations (b : Built S G o M) (F : RingSplit.Frame freeM M.T) (n : ℕ) :
    finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ ↥(FieldNodes.null G ⊓ Label.dim n) ↔
    freeM.d n + finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) := by
  rw [← b.ker, ← frame_rank b F n, add_le_add_iff_left]

/-- Only this direction of the free dimension comparison is required. -/
def FreeCount : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    freeM.d n + finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n)

theorem count_iff (built : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s))
    (en : P.VacuumEnergyZero) (lr : P.LorentzRestored)
    (frame : RingSplit.ShortDistanceFrame freeM P) (s : Selection P.R) :
    FieldEquations P E ↔ FreeCount := by
  constructor
  · intro eq n _
    obtain ⟨F, _⟩ := frame s (en s) (lr s (en s)).1
    exact (frame_equations (built s) F n).mp (eq s n)
  · intro eq t n
    rcases le_or_gt 8 n with hn | hn
    · obtain ⟨F, _⟩ := frame t (en t) (lr t (en t)).1
      exact (frame_equations (built t) F n).mpr (eq n hn)
    exact MassLift.free_rank_seven _ (by omega)

theorem free_count_equal (s : Selection P.R)
    (b : Built s.S (E.G s) (E.o s) (P.limit s))
    (F : RingSplit.Frame freeM (P.limit s).T)
    (nl : P.NullFields) (eq : FieldEquations P E) (n : ℕ) :
    freeM.d n + finrank ℂ ↥(freeNull ⊓ Label.dim n) = finrank ℂ (Label.dim n) := by
  refine le_antisymm ((frame_equations b F n).mp (eq s n)) ?_
  exact (frame_rank b F n).symm.le.trans (Nat.add_le_add_left (nl s n) _)

#print axioms PhysicalSector.frame_rank
#print axioms PhysicalSector.frame_equations
#print axioms PhysicalSector.FreeCount
#print axioms PhysicalSector.count_iff
#print axioms PhysicalSector.free_count_equal
end PhysicalSector
