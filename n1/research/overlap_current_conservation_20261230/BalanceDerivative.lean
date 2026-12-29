import GoT.Lib.Labels
import StressClaim
import CentralSpin

/-!
# Label extensionality and derivative identities under the reduced input

Specialized from GoT.Lib.Labels. All hypotheses below come from LocalStress.Seed.
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem same_field (h : Seed T) {V W : T.L} (e : ∀ f : Test, T.field V f = T.field W f) : V = W := by
  rw [← sub_eq_zero]
  exact h.field_injective _ fun f _ => by rw [map_sub, LinearMap.sub_apply, e, sub_self]

theorem base_dt (h : Seed T) (μ V) (f : Test) :
    T.field (T.der μ V) f = (if μ = 0 then -I else -1 : ℂ) • T.field V (dt μ f) :=
  h.field_der V μ f _ (dt_apply μ f)

theorem even_der (s : Seed T) (μ V) : T.par (T.der μ V) = T.der μ (T.par V) := by
  refine same_field s fun f => ?_
  have c : turn T * T.field (T.der μ V) f = T.field (T.der μ (T.par V)) f * turn T := by
    rw [base_dt s, base_dt s, mul_smul_comm, turn_field s, smul_mul_assoc]
  rw [turn_field s] at c
  have d := congrArg (fun X => X * turn T) c
  simpa only [mul_assoc, twice, mul_one] using d

theorem commuting_der (s : Seed T) (μ ν V) :
    T.der μ (T.der ν V) = T.der ν (T.der μ V) := by
  refine same_field s fun f => ?_
  rw [base_dt s, base_dt s, base_dt s, base_dt s, dt_comm, smul_comm]

theorem commuting_charge (s : Seed T) (α μ V) :
    T.δ α (T.der μ V) = T.der μ (T.δ α V) ∧
      T.δb α (T.der μ V) = T.der μ (T.δb α V) := by
  constructor
  · refine same_field s fun f => ?_
    rw [← (s.variation _ _ _).1, even_der s, base_dt s, base_dt s, base_dt s, ← (s.variation _ _ _).1,
      smul_sub, mul_smul_comm, smul_mul_assoc]
  · refine same_field s fun f => ?_
    rw [← (s.variation _ _ _).2, even_der s, base_dt s, base_dt s, base_dt s, ← (s.variation _ _ _).2,
      smul_sub, mul_smul_comm, smul_mul_assoc]

#print axioms CurrentBalance.same_field
#print axioms CurrentBalance.base_dt
#print axioms CurrentBalance.even_der
#print axioms CurrentBalance.commuting_der
#print axioms CurrentBalance.commuting_charge
end CurrentBalance
