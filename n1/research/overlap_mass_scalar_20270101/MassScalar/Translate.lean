import MassScalar.Local
import MassScalar.Improve

/-! The two Ward brackets act by global translations. Adapted from LocalStress.StressChannels and StressConclusion. No covariance of R is used. -/

noncomputable section

open Filter Topology Set Function
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Charges LatticeDag.WardLabels LocalStress
namespace MassScalar

variable {T : Theory}

theorem left_side (s : LatticeGap.Charges T) (cs : CurrentSpinT T) (sp : ChargeSpinT T)
    (w : LocalStress.Ward T)
    {h f : Test} {ρ τ r : ℝ} (d : InDiamond ρ h) (m : 2*ρ + τ < r)
    (uf : ChargeProfile τ r f) (a b : Fin 2) (V : T.L) :
    action (T.field V h) (T.field (T.δb b (T.J 0 a)) f) =
    action (T.field V h) (T.Q a * T.Qb b + T.Qb b * T.Q a) := by
  have loc := (both_actions w d m uf a).1
  have x := swap_inside parity_twice (par_δb sp b) loc
    (Q := T.Q a) (fun U => (s.variation a U h).1)
    (W := T.Qb b) (fun U => (s.variation b U h).2) V
  have e := (s.variation b (T.J 0 a) f).2
  rw [cs.par.1, map_neg, LinearMap.neg_apply] at e
  rw [← e, add_comm (T.Q a * T.Qb b)]
  exact (congrArg (action (T.field V h)) (odd_sub _ _)).trans x

theorem right_side (s : LatticeGap.Charges T) (cs : CurrentSpinT T) (sp : ChargeSpinT T)
    (w : LocalStress.Ward T)
    {h f : Test} {ρ τ r : ℝ} (d : InDiamond ρ h) (m : 2*ρ + τ < r)
    (uf : ChargeProfile τ r f) (a b : Fin 2) (V : T.L) :
    action (T.field V h) (T.field (T.δ a (T.Jb 0 b)) f) =
    action (T.field V h) (T.Q a * T.Qb b + T.Qb b * T.Q a) := by
  have loc := (both_actions w d m uf b).2
  have x := swap_inside parity_twice (par_δ sp a) loc
    (Q := T.Qb b) (fun U => (s.variation b U h).2)
    (W := T.Q a) (fun U => (s.variation a U h).1) V
  have e := (s.variation a (T.Jb 0 b) f).1
  rw [cs.par.2, map_neg, LinearMap.neg_apply] at e
  rw [← e]
  exact (congrArg (action (T.field V h)) (odd_sub _ _)).trans x

theorem translates (F : Fields T) (gl : Locality T) (s : LatticeGap.Charges T)
    (cs : CurrentSpinT T) (sp : ChargeSpinT T) (cv : CurrentVariationsT T)
    (ev : ∀ μ, T.par (T.R μ) = T.R μ) (a0 : 0 < T.a) (one : OneWard T) : StressCharge T := by
  have w := profiles gl cs one
  intro ν V h f ρ τ r d m uf
  let A := action (T.field V h)
  suffices eq : ∀ μ, A (T.field (T.momentumDensity μ) f) = A (T.U.P μ) from eq ν
  apply translate_components
  intro a b
  apply cancel_scale a0
  have e := (local_density cv F gl ev d m uf a b V).symm
  rw [left_side s cs sp w d m uf, right_side s cs sp w d m uf, s.charge_mixed] at e
  simpa only [map_smul, map_sum] using e

end MassScalar

#print axioms MassScalar.left_side
#print axioms MassScalar.right_side
#print axioms MassScalar.translates
