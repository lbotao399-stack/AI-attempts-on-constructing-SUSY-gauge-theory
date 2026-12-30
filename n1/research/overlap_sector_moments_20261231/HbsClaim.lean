import HgmClaim

/-!
# Recover an entire limiting form from a finite table of mixed readings
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T} {m : ℕ}
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι]

def form (e : Basis ι ℂ V) (A : ι → ι → ℂ) (x y : V) : ℂ :=
  ∑ i, ∑ j, conj (e.repr x i) * (e.repr y j * A i j)

def entry (F : Sector T) (h : Fin m → Test) (L : V →ₗ[ℂ] T.L)
    (e : Basis ι ℂ V) (i j : ι) : ℂ :=
  gram F h (L (e i)) (L (e j))

def TableClaim : Prop :=
  ∀ {T : Theory} {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι] {m : ℕ}
    (F : Sector T) (e : Basis ι ℂ V) (h : ℕ → Fin m → Test) (L : ℕ → V →ₗ[ℂ] T.L)
    (A : ι → ι → ℂ), (∀ i j, Tendsto (fun q => entry F (h q) (L q) e i j) atTop (𝓝 (A i j))) →
    ∀ x y, Tendsto (fun q => gram F (h q) (L q x) (L q y)) atTop (𝓝 (form e A x y))

#print axioms SectorMoments.form
#print axioms SectorMoments.entry
#print axioms SectorMoments.TableClaim
end SectorMoments
