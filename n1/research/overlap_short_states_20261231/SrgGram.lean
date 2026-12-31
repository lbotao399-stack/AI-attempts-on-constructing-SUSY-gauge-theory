import SrgClaim

/-!
# Invertibility of a complex Gram matrix in both directions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

variable {m n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open scoped Matrix

theorem gram_vec (u : Fin m → H) (c : Fin m → ℂ) (i : Fin m) :
    (gram u *ᵥ c) i = ⟪u i,∑ j, c j • u j⟫_ℂ := by
  rw [inner_sum,Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right,mul_comm]
  rfl

theorem kernel_iff (u : Fin m → H) (c : Fin m → ℂ) :
    gram u *ᵥ c = 0 ↔ ∑ j, c j • u j = 0 := by
  constructor
  · intro h
    rw [← inner_self_eq_zero (𝕜 := ℂ),sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left,← gram_vec,h,Pi.zero_apply,mul_zero]
  intro h
  funext i
  rw [gram_vec,h,inner_zero_right,Pi.zero_apply]

theorem independent_iff (u : Fin m → H) :
    LinearIndependent ℂ u ↔ (gram u).det ≠ 0 := by
  rw [Fintype.linearIndependent_iff,ne_eq,← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro h ⟨c,ne,hc⟩
    exact ne (funext (h c ((kernel_iff u c).mp hc)))
  intro h c e i
  have a : c = 0 := Classical.byContradiction fun nc => h ⟨c,nc,(kernel_iff u c).mpr e⟩
  exact congrFun a i

#print axioms ShortSchedule.gram_vec
#print axioms ShortSchedule.kernel_iff
#print axioms ShortSchedule.independent_iff
end ShortSchedule
