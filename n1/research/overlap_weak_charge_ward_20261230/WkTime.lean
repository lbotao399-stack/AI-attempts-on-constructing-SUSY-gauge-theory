import SpatialDer
import StressClaim

/-!
# The factor of i in the smeared continuity equation
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem time_component (s : Seed T) (J : Fin 4 → T.L) (k : ∑ μ, T.der μ (J μ) = 0)
    (f : Test) :
    (-I) • T.field (J 0) (spatialDer 0 f) =
      ∑ j : Fin 3, T.field (J j.succ) (spatialDer j.succ f) := by
  have q := congrArg (fun V => T.field V f) k
  simp only [map_sum, LinearMap.sum_apply,map_zero,LinearMap.zero_apply] at q
  have a (μ : Fin 4) := s.field_der (J μ) μ f _ (spatialDer_apply μ f)
  simp_rw [a] at q
  rw [Fin.sum_univ_succ] at q
  have minus (M : Module.End ℂ T.U.smooth) : (-1 : ℂ) • M = -M := neg_one_smul ℂ M
  simpa only [↓reduceIte, Fin.succ_ne_zero,minus,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] using q

#print axioms WeakWard.time_component
end WeakWard
