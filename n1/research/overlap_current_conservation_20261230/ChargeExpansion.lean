import BalanceDerivative
import BalanceData
import CurrentOdd

/-!
# Anticommuting label operations from the original variation law

The three expansions use GoT.Lib.Labels with only the parity and variation
identities derived from LocalStress.Seed.
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem under_δδ (h : Seed T) (α β V) (f : Test) : T.field (T.δ α (T.δ β V)) f =
    T.Q α * (T.Q β * T.field V f - T.field (T.par V) f * T.Q β) -
      (-(T.Q β * T.field (T.par V) f - T.field V f * T.Q β)) * T.Q α := by
  rw [← (h.variation α _ f).1, odd_delta h, map_neg, ← (h.variation β V f).1]
  congr 2
  change -(T.field (T.δ β (T.par V)) f) = _
  rw [← (h.variation β _ f).1, parity_twice]

theorem under_δb (h : Seed T) (α β V) (f : Test) : T.field (T.δ α (T.δb β V)) f =
    T.Q α * (T.Qb β * T.field V f - T.field (T.par V) f * T.Qb β) -
      (-(T.Qb β * T.field (T.par V) f - T.field V f * T.Qb β)) * T.Q α := by
  rw [← (h.variation α _ f).1, odd_bar h, map_neg, ← (h.variation β V f).2]
  congr 2
  change -(T.field (T.δb β (T.par V)) f) = _
  rw [← (h.variation β _ f).2, parity_twice]

theorem under_bδ (h : Seed T) (α β V) (f : Test) : T.field (T.δb α (T.δ β V)) f =
    T.Qb α * (T.Q β * T.field V f - T.field (T.par V) f * T.Q β) -
      (-(T.Q β * T.field (T.par V) f - T.field V f * T.Q β)) * T.Qb α := by
  rw [← (h.variation α _ f).2, odd_delta h, map_neg, ← (h.variation β V f).1]
  congr 2
  change -(T.field (T.δ β (T.par V)) f) = _
  rw [← (h.variation β _ f).1, parity_twice]

theorem anti (s : Seed T) (d : Data T) (α β : Fin 2) (V : T.L) :
    T.δ α (T.δ β V) + T.δ β (T.δ α V) = 0 := by
  refine same_field s fun f => ?_
  rw [map_add, map_zero, LinearMap.zero_apply]
  change T.field _ f + T.field _ f = 0
  rw [under_δδ s, under_δδ s]
  refine (ring_anti _ _ _ _).trans ?_
  rw [d.charge_anti]
  simp

#print axioms CurrentBalance.under_δδ
#print axioms CurrentBalance.under_δb
#print axioms CurrentBalance.under_bδ
#print axioms CurrentBalance.anti
end CurrentBalance
