import FdEstimate
import FdEnergyStep
import FdGenerator

/-!
# Propagation of the same energy loss through all graph orders
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem propagate : OrderClaim := by
  intro T s c V N h k
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨C,r,p,b⟩ := ih
    obtain ⟨D,t,q,d⟩ := derivative_bound r
    refine ⟨C * D,t,mul_nonneg p q,fun f v => ?_⟩
    have y := b f (T.U.energy 1 v)
    rw [← iterate] at y
    have z := (b (dt 0 f) v).trans
      (mul_le_mul_of_nonneg_left (gain s (k+N) v) (mul_nonneg p (apply_nonneg _ _)))
    refine (step c k V f v).trans ((add_le_add y z).trans ?_)
    rw [← add_mul,← mul_add,mul_assoc C D,show k.succ + N = k + N + 1 by omega]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (d f) p) (norm_nonneg _)

theorem energy : EnergyClaim := by
  intro T s b a m V
  obtain ⟨N,C,r,h⟩ := b V
  have j : EnergyOrder T V N 0 := by
    refine ⟨|C|,r,abs_nonneg _,fun f v => ?_⟩
    rw [Point.energy_zero,zero_add]
    exact (h f v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _)) (norm_nonneg _))
  refine ⟨N,fun k => ?_⟩
  obtain ⟨D,t,_,z⟩ := propagate s (generator b a m) V N j k
  exact ⟨D,t,z⟩

#print axioms FieldReconstruction.propagate
#print axioms FieldReconstruction.energy
end FieldReconstruction
