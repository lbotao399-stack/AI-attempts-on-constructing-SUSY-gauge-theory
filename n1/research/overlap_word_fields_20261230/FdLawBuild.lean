import FdLawUnique
import FdBuildEnd
import EbWEnd
import GoT.Proof.SymbolBound
import GoT.Proof.VectorMeasure
import GoT.Proof.BorelCalculus

/-!
# From finite kernel estimates to a uniquely determined operator on the smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {E : I → T.U.smooth} {K : Kernel T I} {F : OperatorField T}

theorem reads_matrix {b : MatrixForm T} (a : Matches E K b) (r : Represents T b F) :
    Reads E K F := by
  intro V f i j
  have p := a V f (OsReflection.atom i) (OsReflection.atom j)
  rw [OsReflection.on_atoms,read_atom,read_atom,r] at p
  exact p.symm

theorem construct_kernel : KernelConstruction := by
  intro T I E K W s d a p t
  obtain ⟨b,⟨m,j,k⟩,-⟩ := WordEstimate.words E K s a p t
  obtain ⟨B⟩ := Proof.BorelCalculus (Proof.VectorMeasure Proof.SymbolBound) T.H T.U s
  obtain ⟨F,⟨r,-,g⟩,-⟩ := scalar_field B b j k
  have q := reads_matrix m r
  exact ⟨F,⟨q,g⟩,fun _ z => reads_unique d a z.1 q z.2 g⟩

#print axioms FieldReconstruction.reads_matrix
#print axioms FieldReconstruction.construct_kernel
end FieldReconstruction
