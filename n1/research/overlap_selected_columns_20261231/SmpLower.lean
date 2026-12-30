import SmpSpan

/-!
# One central table supplies both inequalities and all the scalar tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {C : Central M.T} {A : Set (Sample M.T)}

theorem of_columns (b : Built S G o M) (F : Frame freeM M.T)
    {W : C.Λ → Sector M.T} (a : Fibres C W) (h : ColumnTests M C) :
    NullBound M ∧ FiniteTests C := by
  obtain ⟨A,ca,hc,v⟩ := h
  choose L g using v
  have t := samples_table b.fields a hc
  have q : ∀ᵐ x ∂C.μ, ∀ n, Detects M (L n) (fun j : A => sampleValue (W x) j.val) :=
    ae_all_iff.mpr (fun n => point b.spaces t ca (L n) (g n))
  letI := C.prob
  obtain ⟨y,hy⟩ := q.exists
  refine ⟨(lower_iff b).mpr (fun n => (covers b F (hy n)).1),A,ca,hc,_,t,?_⟩
  filter_upwards [q] with x hx
  rw [finite_iff b.spaces]
  intro V c e
  obtain ⟨n,p⟩ := b.spaces.dim_top V
  exact separate b F (hx n) V p c e

#print axioms SectorTests.of_columns
end SectorTests
