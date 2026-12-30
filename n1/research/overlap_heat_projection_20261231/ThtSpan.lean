import ThtClaim

/-!
# The orthogonal complement of translation differences consists of invariant vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U : PoincareRep H}

def jumps (U : PoincareRep H) : Submodule ℂ H :=
  Submodule.span ℂ {w : H | ∃ (a : E4) (z : H), w = U.trans a z - z}

theorem invariant {u : H} (hu : u ∈ (jumps U)ᗮ) (a : E4) : U.trans a u = u := by
  have h := (Submodule.mem_orthogonal _ _).mp hu (U.trans a u - u)
    (Submodule.subset_span ⟨a,u,rfl⟩)
  rw [inner_sub_left,sub_eq_zero] at h
  have h' : ⟪u,U.trans a u⟫_ℂ = ⟪u,u⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg conj h
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,(U.trans a).inner_map_map,h,h',sub_self]

theorem residual [CompleteSpace H] {v w : H} (h : Projects U v w) :
    v - w ∈ closure (jumps U : Set H) := by
  rw [← Submodule.topologicalClosure_coe,← Submodule.orthogonal_orthogonal_eq_closure,
    SetLike.mem_coe,Submodule.mem_orthogonal]
  intro u hu
  rw [inner_sub_right,h.2 u (invariant hu),sub_self]

#print axioms HeatLimit.jumps
#print axioms HeatLimit.invariant
#print axioms HeatLimit.residual
end HeatLimit
