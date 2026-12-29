import GoT.Defs

/-!
# The invariant line and commutation on it
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

def Invariant (T : Theory) := ∀ x, T.U.trans x T.Ω = T.Ω
def UniqueLine (T : Theory) :=
  ∀ v, (∀ x, T.U.trans x v = v) → v ∈ Submodule.span ℂ {(T.Ω : T.H)}

theorem line (ht : Invariant T) (hu : UniqueLine T) (A : SL2) :
    ∃ c : ℂ, c • (T.Ω : T.H) = T.U.lor A T.Ω := by
  apply Submodule.mem_span_singleton.mp
  apply hu
  intro x
  apply (T.U.lor A⁻¹).injective
  rw [T.U.covariant]
  have m : T.U.lor A⁻¹ (T.U.lor A T.Ω) = T.Ω := by
    change T.U.lor (A⁻¹) (T.U.lor A T.Ω) = T.Ω
    rw [map_inv]
    exact (T.U.lor A).symm_apply_apply _
  rw [m]
  exact ht _

theorem commute (ht : Invariant T) (hu : UniqueLine T) (A B : SL2) :
    T.U.lor (A*B) T.Ω = T.U.lor (B*A) T.Ω := by
  obtain ⟨c,h⟩ := line ht hu A
  obtain ⟨d,k⟩ := line ht hu B
  rw [map_mul, map_mul]
  change T.U.lor A (T.U.lor B T.Ω) = T.U.lor B (T.U.lor A T.Ω)
  rw [← k, ← h, map_smul, map_smul, ← h, ← k, smul_comm]

#print axioms VacuumBalance.Invariant
#print axioms VacuumBalance.UniqueLine
#print axioms VacuumBalance.line
#print axioms VacuumBalance.commute
end VacuumBalance
