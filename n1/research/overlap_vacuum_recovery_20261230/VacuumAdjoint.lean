import GoT.Lib.Labels
import VacuumCharges
import CurrentOdd

/-!
# Adjoint transport through even and odd variations
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

open LocalStress

theorem odd_sign {R : Type*} [Ring R] (q f : R) :
    f * -q - -q * -f = -(q * f - -f * q) := by noncomm_ring

theorem q_adj (s : Seed T) (a : Fin 2) : IsAdj (T.Q a) (-T.Qb a) := by
  intro v w
  rw [charge_right s]
  simp

theorem even_adj (s : Seed T) (a : Fin 2) (X Y : T.L) (f g : Test)
    (px : T.par X = X) (py : T.par Y = Y) (u : IsAdj (T.field X f) (T.field Y g)) :
    IsAdj (T.field (T.δ a X) f) (T.field (T.δb a Y) g) := by
  have z := ((q_adj s a).mul u).sub (u.mul (q_adj s a))
  rw [← (s.variation a X f).1, px, ← (s.variation a Y g).2, py]
  rw [GoT.ring_swap] at z
  exact z

theorem odd_adj (s : Seed T) (a : Fin 2) (X Y : T.L) (f g : Test)
    (px : T.par X = -X) (py : T.par Y = -Y) (u : IsAdj (T.field X f) (T.field Y g)) :
    IsAdj (T.field (T.δ a X) f) (-(T.field (T.δb a Y) g)) := by
  have m : IsAdj (-(T.field X f)) (-(T.field Y g)) := by
    intro v w
    simp only [LinearMap.neg_apply, Submodule.coe_neg, inner_neg_left, inner_neg_right]
    rw [u]
  have z := ((q_adj s a).mul u).sub (m.mul (q_adj s a))
  rw [← (s.variation a X f).1, px, ← (s.variation a Y g).2, py]
  simp only [map_neg, LinearMap.neg_apply]
  rw [odd_sign] at z
  exact z

#print axioms VacuumBalance.odd_sign
#print axioms VacuumBalance.q_adj
#print axioms VacuumBalance.even_adj
#print axioms VacuumBalance.odd_adj
end VacuumBalance
