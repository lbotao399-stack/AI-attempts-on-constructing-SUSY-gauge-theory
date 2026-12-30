import ChVSymbols
import VaEnd

/-!
# The positive-time spectral semigroup and its diagonal Laplace transform
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

theorem heat_le {t : ℝ} (h : 0 ≤ t) (p : E4) : ‖heat t p‖ ≤ 1 := by
  rw [heat,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (le_max_right _ _)

theorem heat_bdd {t : ℝ} (h : 0 ≤ t) : BddSymbol (heat t) := by
  refine ⟨?_,1,heat_le h⟩
  unfold heat
  fun_prop

theorem heat_origin (t : ℝ) : heat t 0 = 1 := by simp [heat]

theorem heat_semigroup : HeatClaim := by
  intro T B
  refine ⟨fun t ht => ⟨B.bound _ (heat_bdd ht) _ (heat_le ht),fun v => ?_⟩,?_,?_⟩
  · rw [B.measure _ (heat_bdd ht)]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ p ∂B.μ v, p ∈ forwardCone from B.support v] with p hp
    rw [heat,max_eq_left hp.1]
  · have a : heat 0 = fun _ => 1 := funext fun p => by simp [heat]
    rw [a,B.one]
  · intro t u ht hu
    have k : heat (t + u) = fun p => heat t p * heat u p := by
      funext p
      simp only [heat,neg_add,add_mul,Real.exp_add,Complex.ofReal_mul]
    rw [k,B.mul _ _ (heat_bdd ht) (heat_bdd hu)]

#print axioms ChiralValues.heat_le
#print axioms ChiralValues.heat_bdd
#print axioms ChiralValues.heat_origin
#print axioms ChiralValues.heat_semigroup
end ChiralValues
