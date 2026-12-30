import SfrClaim
import PsgEnd

/-!
# The read kernel is invisible to every sector Gram matrix
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open Module LatticeDag.RingSplit

theorem null_from_sectors : NullSectorClaim := by
  intro P sf z dec s n
  obtain ⟨D,hD⟩ := dec s
  letI := D.prob
  obtain ⟨x,hx⟩ := (sf s (z s) D hD).exists
  obtain ⟨_,T,m,_,h,Γ,_,_,_,_,_,t,ker⟩ := hx n
  let M := P.limit s
  let A := D.F x
  refine rank_dim (J := Label.dim n) (LinearMap.ker M.read) freeNull T
    (fun q W => ∑ b, innerₛₗ ℂ (A.field (M.read (T q W)) (h q b) A.Ω : A.H) ∘ₗ
      A.U.smooth.subtype ∘ₗ LinearMap.applyₗ A.Ω ∘ₗ LinearMap.applyₗ (h q b) ∘ₗ A.field ∘ₗ
        M.read ∘ₗ (Label.dim n).subtype ∘ₗ T q) Γ ?_ ?_ (fun V hV => ker V (hV V))
  · intro q W V hV
    have a : M.read (T q V) = 0 := LinearMap.mem_ker.mp hV
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    change ⟪(A.field (M.read (T q W)) (h q b) A.Ω : A.H),
      (A.field (M.read (T q V)) (h q b) A.Ω : A.H)⟫_ℂ = 0
    rw [a]
    simp
  intro W V
  simp only [LinearMap.sum_apply]
  exact t V W

theorem sector_bound : BoundClaim := by
  intro P E l c z y sf
  refine null_from_sectors sf z fun s => ?_
  have b := Recon.builtLattice P E l c s
  obtain ⟨_,q,_,_,u,_⟩ := y s
  have o : Operators (P.limit s).T := ⟨b.fields,b.locality,b.relativity,q,u⟩
  obtain ⟨C⟩ := Recon.centralMeasure _ b.spaces b.fields b.locality b.relativity
  obtain ⟨F,_,d⟩ := charged b.spaces b.rotations o C
  exact ⟨family C F,d⟩

#print axioms SourcedLimits.null_from_sectors
#print axioms SourcedLimits.sector_bound
end SourcedLimits
