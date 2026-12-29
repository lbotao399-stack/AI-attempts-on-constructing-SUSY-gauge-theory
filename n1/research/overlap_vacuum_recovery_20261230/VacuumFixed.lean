import VacuumShear
import VacuumLine

/-!
# Elementary shears act trivially on the one dimensional vacuum line
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

theorem upper_fixed (ht : Invariant T) (hu : UniqueLine T) (z : ℂ) :
    T.U.lor (upper z) T.Ω = T.Ω := by
  let x := z / 3
  have h := commute ht hu (upper x) diag
  rw [upper_scale, show 4*x = x + z by unfold x; ring, upper_add, mul_assoc] at h
  rw [map_mul, map_mul] at h
  change T.U.lor (upper x) (T.U.lor diag T.Ω) = T.U.lor (upper x) (T.U.lor (upper z * diag) T.Ω) at h
  have e := (T.U.lor (upper x)).injective h
  rw [commute ht hu (upper z) diag, map_mul] at e
  exact (T.U.lor diag).injective e.symm

theorem lower_fixed (ht : Invariant T) (hu : UniqueLine T) (z : ℂ) :
    T.U.lor (lower z) T.Ω = T.Ω := by
  let x := z / 3
  have h := commute ht hu (lower x) diag
  rw [lower_scale, show 4*x = x + z by unfold x; ring, lower_add, map_mul, map_mul, map_mul] at h
  change T.U.lor diag (T.U.lor (lower x) (T.U.lor (lower z) T.Ω)) =
    T.U.lor diag (T.U.lor (lower x) T.Ω) at h
  exact (T.U.lor (lower x)).injective ((T.U.lor diag).injective h)

#print axioms VacuumBalance.upper_fixed
#print axioms VacuumBalance.lower_fixed
end VacuumBalance
