import SpinClaim
import ChargeExpansion

/-!
# Adjoint charges and anticommutation on both label spaces
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

open CurrentBalance

theorem bar_pair (s : Seed T) (d : SpinData T) (α β : Fin 2) :
    T.Qb α * T.Qb β + T.Qb β * T.Qb α = 0 := by
  apply LinearMap.ext
  intro v
  have e (w : T.U.smooth) :
      ⟪(w : T.H), ((T.Qb α (T.Qb β v) + T.Qb β (T.Qb α v) : T.U.smooth) : T.H)⟫_ℂ = 0 := by
    rw [Submodule.coe_add, inner_add_right, s.charge_star, s.charge_star, s.charge_star,
      s.charge_star, neg_neg, neg_neg, ← inner_add_left, ← Submodule.coe_add]
    change ⟪(((T.Q β * T.Q α + T.Q α * T.Q β) w) : T.H), (v : T.H)⟫_ℂ = 0
    rw [d.charge_anti]
    simp
  apply Subtype.ext
  change ((T.Qb α (T.Qb β v) + T.Qb β (T.Qb α v) : T.U.smooth) : T.H) = 0
  exact inner_self_eq_zero.mp (e _)

theorem under_bb (h : Seed T) (α β V) (f : Test) : T.field (T.δb α (T.δb β V)) f =
    T.Qb α * (T.Qb β * T.field V f - T.field (T.par V) f * T.Qb β) -
      (-(T.Qb β * T.field (T.par V) f - T.field V f * T.Qb β)) * T.Qb α := by
  rw [← (h.variation α _ f).2, odd_bar h, map_neg, ← (h.variation β V f).2]
  congr 2
  change -(T.field (T.δb β (T.par V)) f) = _
  rw [← (h.variation β _ f).2, parity_twice]

theorem anti_left (s : Seed T) (d : SpinData T) (α β : Fin 2) (V : T.L) :
    T.δ α (T.δ β V) + T.δ β (T.δ α V) = 0 := by
  refine same_field s fun f => ?_
  rw [map_add, map_zero, LinearMap.zero_apply]
  change T.field _ f + T.field _ f = 0
  rw [under_δδ s, under_δδ s]
  refine (ring_anti _ _ _ _).trans ?_
  rw [d.charge_anti]
  simp

theorem anti_right (s : Seed T) (d : SpinData T) (α β : Fin 2) (V : T.L) :
    T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0 := by
  refine same_field s fun f => ?_
  rw [map_add, map_zero, LinearMap.zero_apply]
  change T.field _ f + T.field _ f = 0
  rw [under_bb s, under_bb s]
  refine (ring_anti _ _ _ _).trans ?_
  rw [bar_pair s d]
  simp

#print axioms TraceBalance.bar_pair
#print axioms TraceBalance.under_bb
#print axioms TraceBalance.anti_left
#print axioms TraceBalance.anti_right
end TraceBalance
