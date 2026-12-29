import BalanceMomentum
import ChargeExpansion

/-!
# Mixed charge law on labels without stress conservation

Specialized from the mixed part of GoT.labelAlgebra.
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem mixed (h : Seed T) (d : Data T) (α β : Fin 2) (V : T.L) :
    T.δ α (T.δb β V) + T.δb β (T.δ α V) = (T.a : ℂ) • T.dd α β V := by
  refine same_field h fun f => ?_
  rw [map_add, map_smul]
  change T.field _ f + T.field _ f = (T.a : ℂ) • T.field _ f
  rw [under_δb h, under_bδ h]
  refine (ring_anti _ _ _ _).trans ?_
  rw [h.charge_mixed]
  refine (alg_mixed _ _ _ _).symm.trans ?_
  congr 1
  have t : T.field (T.dd α β V) f = ∑ μ, tm μ α β • T.field (T.der μ V) f := by
    simp [Theory.dd, LinearMap.sum_apply]
  rw [t]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have q := momentum h d μ V f
  refine (congrArg (fun X => -(pauli μ α β • X)) q).trans ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  fin_cases μ <;> simp [tm, pauli] <;> ring

theorem mixed_low (s : Seed T) (d : Data T) (α β : Fin 2) :
    T.δ α (T.lamb β) = (T.a : ℂ) • T.dd α β T.φb := by
  have m := mixed s d α β T.φb
  rwa [(d.chiral α).2, map_zero, add_zero] at m

#print axioms CurrentBalance.mixed
#print axioms CurrentBalance.mixed_low
end CurrentBalance
