import PsnVanish

/-!
# Vanishing on the full smooth domain and the dimension criterion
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

theorem charge : ChargeClaim := by
  intro T a p d α
  have z : T.Q α = 0 := by
    apply LinearMap.ext
    intro u
    have b := on_part a d (even_part u) α
    have c := on_part a d (odd_part u) α
    have e : (2 : ℂ) • T.Q α u = 0 := by
      rw [two_smul,← map_add,show u + u = (u + lo T (-1) u) + (u - lo T (-1) u) by abel,
        map_add,b,c,add_zero]
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  refine ⟨z,?_⟩
  apply LinearMap.ext
  intro u
  have e := a.charge_star α u (T.Qb α u)
  rw [z,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_left,neg_zero,inner_self_eq_zero] at e
  exact Subtype.ext e

theorem infinite : InfiniteClaim := by
  rintro T a ⟨α,h⟩ p d
  exact h (charge a d α).1

#print axioms ParitySectors.charge
#print axioms ParitySectors.infinite
end ParitySectors
