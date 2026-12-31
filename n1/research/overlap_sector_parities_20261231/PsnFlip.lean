import PsnClaim
import PsdEnd

/-!
# A central spin rotation changes the sign of every undotted charge
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ParitySectors

variable {T : Theory} {v : T.H} {p : Bool}
variable {α : Fin 2} {u : T.U.smooth}

theorem double (u : T.U.smooth) : lo T (-1) (lo T (-1) u) = u := by
  change (lo T (-1) * lo T (-1)) u = u
  rw [← lo_mul,neg_mul_neg,one_mul,lo_one,Module.End.one_apply]

theorem flip (a : ChargeLaws T) (α : Fin 2) (u : T.U.smooth) :
    lo T (-1) (T.Q α u) = -T.Q α (lo T (-1) u) := by
  apply Subtype.ext
  have h := a.charge_lor (-1) α u
  rw [inv_neg_one] at h
  fin_cases α <;> simpa [lo,Fin.sum_univ_two] using h

theorem even_part (u : T.U.smooth) : ((u + lo T (-1) u : T.U.smooth) : T.H) ∈ wing T false := by
  rw [wing_mem,if_neg (by decide)]
  change (lo T (-1) (u + lo T (-1) u) : T.H) = _
  rw [map_add,double,add_comm]

theorem odd_part (u : T.U.smooth) : ((u - lo T (-1) u : T.U.smooth) : T.H) ∈ wing T true := by
  rw [wing_mem,if_pos rfl]
  change (lo T (-1) (u - lo T (-1) u) : T.H) = _
  rw [map_sub,double,Submodule.coe_sub,Submodule.coe_sub,neg_sub]

theorem switches (a : ChargeLaws T) (h : (u : T.H) ∈ wing T p) (α : Fin 2) :
    (T.Q α u : T.H) ∈ wing T (!p) := by
  have e : lo T (-1) u = if p then -u else u := by
    apply Subtype.ext
    cases p <;> exact wing_mem.mp h
  rw [wing_mem]
  change (lo T (-1) (T.Q α u) : T.H) = _
  rw [flip a,e]
  cases p <;> simp

#print axioms ParitySectors.double
#print axioms ParitySectors.flip
#print axioms ParitySectors.even_part
#print axioms ParitySectors.odd_part
#print axioms ParitySectors.switches
end ParitySectors
