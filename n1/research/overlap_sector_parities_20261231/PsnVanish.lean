import PsnFlip
import LatticeDag.SectorNodes

/-!
# A finite parity forces every charge to vanish on either homogeneous part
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

theorem range_zero (a : ChargeLaws T) (h : ∀ x, T.U.trans x (T.Q α u) = T.Q α u) :
    T.Q α u = 0 := by
  have b := a.charge_star α (T.Q α u) u
  symm at b
  rw [(charges_fixed a _ h α).2,Submodule.coe_zero,inner_zero_right,
    neg_eq_zero,inner_self_eq_zero] at b
  exact Subtype.ext b

theorem on_part (a : ChargeLaws T) (d : FiniteDimensional ℂ (wing T p))
    {s : Bool} (h : (u : T.H) ∈ wing T s) (α : Fin 2) : T.Q α u = 0 := by
  by_cases e : s = p
  · subst s
    exact (charges_fixed a u (small_wing d _ h) α).1
  have k : (!s) = p := by cases s <;> cases p <;> simp_all only [not_true_eq_false,Bool.not_false,Bool.not_true]
  apply range_zero a
  apply small_wing d
  rw [← k]
  exact switches a h α

#print axioms ParitySectors.range_zero
#print axioms ParitySectors.on_part
end ParitySectors
