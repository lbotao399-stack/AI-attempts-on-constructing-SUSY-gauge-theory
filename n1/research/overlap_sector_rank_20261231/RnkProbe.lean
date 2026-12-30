import RnkTest
import RnkEnd
import DtrDual
import RowFinite

/-!
# Recovering all free coordinates from finitely many evaluations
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

theorem free_probes (n : ℕ) (V : Label.dim n) :
    (∀ j, readFree n j V = 0) ↔ (V : Label) ∈ freeNull := by
  rw [freeNull,Submodule.mem_iInf]
  constructor
  · intro h x
    apply LinearMap.mem_ker.mpr
    exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun y => h ⟨x,y⟩
  rintro h ⟨x,y⟩
  exact (congrArg y (LinearMap.mem_ker.mp (h x))).trans (map_zero _)

theorem finite_readings (h : FreeIndependent) : FreeReadings := by
  classical
  intro n
  obtain ⟨F,hF⟩ := h n
  let b : Basis (Fin (freeM.d n)) ℂ (freeM.X n) := (EuclideanSpace.basisFun (Fin (freeM.d n)) ℂ).toBasis
  let r (j : ProbeSpace) := (readFree n j).comp F
  obtain ⟨s,h⟩ := select_kernels r
  have e (i : Fin (freeM.d n)) : ∃ c : ↥s → ℂ, ∀ v,
      ∑ u : ↥s, c u * r u.val v = b.repr v i := by
    apply solve (fun u : ↥s => r u.val) ((Finsupp.lapply i).comp b.repr.toLinearMap)
    intro v a
    have z := hF v ((free_probes n _).mp (h v (fun j hj => a ⟨j,hj⟩)))
    rw [z,map_zero]
  choose c hc using e
  refine ⟨F,b,s,c,fun i j => ?_⟩
  simpa only [r,LinearMap.comp_apply,Basis.repr_self,Finsupp.single_apply] using hc i (b j)

#print axioms SourcedLimits.free_probes
#print axioms SourcedLimits.finite_readings
end SourcedLimits
