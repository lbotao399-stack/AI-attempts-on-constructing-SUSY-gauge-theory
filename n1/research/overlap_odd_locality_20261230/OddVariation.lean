import BalanceMixed
import CurrentOdd
import Components

/-!
# From the two parity actions to locality with an odd variation
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance

theorem slide {R : Type*} [Ring R] {q x y : R}
    (c : x * y = y * x) (b : (q * x - -x * q) * y = y * (q * x - -x * q)) :
    x * (q * y - y * q) + (q * y - y * q) * x = 0 := by
  linear_combination (norm := noncomm_ring) b - q * c - c * q

theorem varied (s : Seed T) (V W : T.L) (f g : Test) (h : Spacelike f g)
    (p : T.par V = -V) (e : T.par W = W) (a : Fin 2) :
    T.field V f * T.field (T.δ a W) g + T.field (T.δ a W) g * T.field V f = 0 ∧
    T.field V f * T.field (T.δb a W) g + T.field (T.δb a W) g * T.field V f = 0 := by
  have k : Spacelike g f := by
    intro y gy x fx
    have l := h x fx y gy
    rw [← neg_sub (x 0) (y 0), neg_sq, ← neg_sub x y]
    simpa only [spaceSq, PiLp.neg_apply, neg_sq] using l
  have c := (s.local_even W V e g f k).symm
  constructor
  · have b := s.local_even (T.δ a V) W (by rw [odd_delta s, p, map_neg, neg_neg]) f g h
    rw [← (s.variation a V f).1, p, map_neg, LinearMap.neg_apply] at b
    rw [← (s.variation a W g).1, e]
    exact slide c b
  · have b := s.local_even (T.δb a V) W (by rw [odd_bar s, p, map_neg, neg_neg]) f g h
    rw [← (s.variation a V f).2, p, map_neg, LinearMap.neg_apply] at b
    rw [← (s.variation a W g).2, e]
    exact slide c b

#print axioms OddLocal.slide
#print axioms OddLocal.varied
end OddLocal
