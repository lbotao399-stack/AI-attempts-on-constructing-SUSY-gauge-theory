import BothActions
import CurrentOdd
import VariationDensity

/-!
# Both local mixed brackets act by the same global generator
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem odd_sub {A : Type*} [Ring A] (q x : A) :
    q*x - (-x)*q = q*x + x*q := by rw [_root_.neg_mul, sub_neg_eq_add]

theorem left_channel (s : Seed T) (w : Ward T)
    {h f : Test} {ρ τ r : ℝ} (d : InDiamond ρ h) (m : 2*ρ + τ < r)
    (uf : ChargeProfile τ r f) (a b : Fin 2) (V : T.L) :
    action (T.field V h) (T.field (T.δb b (T.J 0 a)) f) =
    action (T.field V h) (T.Q a * T.Qb b + T.Qb b * T.Q a) := by
  have loc := (both_actions w d m uf a).1
  have x := swap_inside parity_twice (odd_bar s b) loc
    (Q := T.Q a) (fun U => (s.variation a U h).1)
    (W := T.Qb b) (fun U => (s.variation b U h).2) V
  have e := (s.variation b (T.J 0 a) f).2
  rw [current_odd s, map_neg, LinearMap.neg_apply] at e
  rw [← e, add_comm (T.Q a * T.Qb b)]
  exact (congrArg (action (T.field V h)) (odd_sub _ _)).trans x

theorem right_channel (s : Seed T) (w : Ward T)
    {h f : Test} {ρ τ r : ℝ} (d : InDiamond ρ h) (m : 2*ρ + τ < r)
    (uf : ChargeProfile τ r f) (a b : Fin 2) (V : T.L) :
    action (T.field V h) (T.field (T.δ a (T.Jb 0 b)) f) =
    action (T.field V h) (T.Q a * T.Qb b + T.Qb b * T.Q a) := by
  have loc := (both_actions w d m uf b).2
  have x := swap_inside parity_twice (odd_delta s a) loc
    (Q := T.Qb b) (fun U => (s.variation b U h).2)
    (W := T.Q a) (fun U => (s.variation a U h).1) V
  have e := (s.variation a (T.Jb 0 b) f).1
  rw [mirror_odd s, map_neg, LinearMap.neg_apply] at e
  rw [← e]
  exact (congrArg (action (T.field V h)) (odd_sub _ _)).trans x

#print axioms LocalStress.odd_sub
#print axioms LocalStress.left_channel
#print axioms LocalStress.right_channel
end LocalStress
